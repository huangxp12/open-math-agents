import OMAReductions.R_oeis_a269361_R1_H1_R1_H1_R1

-- Step oeis-a269361.R1.H1.R1.H1.R1.H1 of @walterreade's split.
-- Credit: @huangxp12
-- Source: https://oeis.org/A269361
-- The implication holds without either the prime or exceptional-neighbor
-- hypothesis. These 59 pairs give paths 1 -> u -> w -> p for all 250
-- integers in the interval congruent to 1 modulo 4. The kernel checks
-- the fixed edges separately from the last edge. The bit test uses
-- @JinhyeokYun's FibGraph.fibOfMask in the merged R1 reduction.

namespace A269361Paths
open OMA.S_oeis_a269361

private def bridges : List (ℕ × ℕ) := [
  (1,1),(1,5),(1,33),(1,17),(1,9),(9,61),(1,37),
  (133,77),(5,29),(1,41),(1,65),(17,249),(1,133),(1,21),
  (69,157),(21,125),(1,161),(1,261),(1,137),(1,149),(265,317),
  (133,141),(17,309),(9,121),(1,69),(5,269),(17,241),(1,145),
  (37,253),(1,81),(1,265),(1,277),(5,237),(5,117),(1,549),
  (517,333),(1,337),(33,1013),(289,1141),(73,1017),(1,73),(1,165),
  (1,329),(17,153),(1,545),(17,281),(1,517),(2133,1229),(73,509),
  (37,1005),(1,593),(17,245),(1,273),(5,465),(41,233),(1,1061),
  (17,501),(1,289),(37,589)]

private def mask (x : ℕ) := decide (x &&& (2*x) = 0)

private theorem firstTwo : bridges.all (fun z =>
    decide (0 < z.1) && mask z.1 && decide (0 < z.2) && mask (z.1*z.2)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem lastEdge : (List.range 250).all (fun i =>
    bridges.any (fun z => mask (z.2*(8193 + 4*i)))) = true := by
  decide +kernel

private theorem reach (p : ℕ) (lo : 8191 < p) (hi : p ≤ 9191) (hr : p%4 = 1) :
    Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u*v)) 1 p := by
  let i := (p-8193)/4
  have hi' : i < 250 := by dsimp [i]; omega
  have eq : 8193 + 4*i = p := by dsimp [i]; omega
  have last := List.all_eq_true.mp lastEdge i (List.mem_range.mpr hi')
  change bridges.any (fun z => mask (z.2*(8193+4*i))) = true at last
  rw [eq] at last
  obtain ⟨z,hz,last⟩ := List.any_eq_true.mp last
  have first := List.all_eq_true.mp firstTwo z hz
  simp only [mask, Bool.and_eq_true, decide_eq_true_eq] at first last
  obtain ⟨⟨⟨hu,hf⟩,hw⟩,he⟩ := first
  exact Relation.ReflTransGen.head ⟨hu, by simpa using FibGraph.fibOfMask hf⟩
    (Relation.ReflTransGen.head ⟨hw, FibGraph.fibOfMask he⟩
      (Relation.ReflTransGen.single ⟨by omega, FibGraph.fibOfMask last⟩))

end A269361Paths

theorem OMA.solution : OMA.R_oeis_a269361_R1_H1_R1_H1_R1.H1 := by
  intro p lo hi _ hr _
  exact A269361Paths.reach p lo hi hr
