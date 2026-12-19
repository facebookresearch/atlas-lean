/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.StableBucketRankings
import Mathlib.Tactic

/-!
# Incomparable server menus on three labels

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.3, pp. 66–67, discusses static hashing. The ranking and
menu-replacement computations here test a different, dynamic assignment law.
-/

open Finset Equiv Cslib.Algorithms.StableBucketRankings

namespace CslibTest.Algorithms.StableBucketRankings

/-- **A shared ranking loses to a coupling tailored to two incomparable menus.**
For $S=\{0,1\}$ and $T=\{1,2\}$, only two of six rankings preserve the winner. The best
coupling keeps one half instead, pairing $1$ with itself and $0$ with $2$. Peeling the
rule that exchanges the ranks of $0$ and $2$ recovers its descending server list.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.3, p. 67, treats a static dictionary. The example checks
the difference between dynamic ranking consistency and pair-specific optimal agreement. -/
public theorem replacement :
    let S : Finset (Fin 3) := {0, 1}
    let T : Finset (Fin 3) := {1, 2}
    let p (U : Finset (Fin 3)) (x) : ℝ := if x ∈ U then 1 / U.card else 0
    peel (ranked (Equiv.swap (0 : Fin 3) 2)) univ = [2, 1, 0] ∧
    (univ.filter fun σ : Perm (Fin 3) ↦ (ranked σ).pick S (by decide) =
      (ranked σ).pick T (by decide)).card = 2 ∧
    IsGreatest {t | ∃ C, Couples (p S) (p T) C ∧ ∑ i, C i i = t} (1 / 2) ∧ (2 / 6 : ℝ) < 1 / 2 := by
  intro S T p; refine ⟨?_, by decide +kernel, ?_, by norm_num⟩
  · rw [peel]; simp only [dite_eq_left (by decide : (univ : Finset (Fin 3)).Nonempty)]
    decide +kernel
  · have H := optimal S T (by decide) (by decide)
    simpa only [p, show (S ∩ T).card = 1 by decide, show S.card = 2 by decide,
      show T.card = 2 by decide, Nat.cast_one, Nat.cast_ofNat, max_self] using H

-- Importing-module use of the deletion rule: for any shared ranking, if the winner on the
-- full menu survives the removal of server `2`, it still wins on `{0, 1}`.
example (σ : Perm (Fin 3))
    (h : (ranked σ).pick univ univ_nonempty ∈ ({0, 1} : Finset (Fin 3))) :
    (ranked σ).pick {0, 1} (by decide) = (ranked σ).pick univ univ_nonempty :=
  rank_stable σ univ {0, 1} univ_nonempty (by decide) (subset_univ _) h

-- Constructing a concrete coupling of the uniform laws on `{0, 1}` and `{1, 2}`: mass `1/2`
-- on the pair `(1, 1)` and `1/2` on `(0, 2)`; its trace is `1/2`.
example :
    let p (U : Finset (Fin 3)) (x : Fin 3) : ℝ := if x ∈ U then 1 / U.card else 0
    let C : Fin 3 → Fin 3 → ℝ := fun i j ↦ if (i = 1 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then 1/2 else 0
    Couples (p {0, 1}) (p {1, 2}) C ∧ ∑ i, C i i = 1 / 2 := by
  intro p C
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · dsimp only [C]; split_ifs <;> norm_num
  · fin_cases i <;> simp [p, C]
  · fin_cases j <;> simp [p, C]
  · simp [C, Fin.sum_univ_three]

-- Unpacking a coupling: its row and column sums are the prescribed marginals, so its total
-- mass is the total mass of either marginal.
example (u v : Fin 3 → ℝ) (C : Fin 3 → Fin 3 → ℝ) (hC : Couples u v C) :
    ∑ i, u i = ∑ j, v j := by
  obtain ⟨-, rows, cols⟩ := hC
  simp_rw [← rows, ← cols]
  exact Finset.sum_comm

-- Diagonal mass is not agreement probability without normalisation: the zero matrix couples
-- the zero marginals.
example : Couples (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨fun _ _ ↦ le_rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩

end CslibTest.Algorithms.StableBucketRankings
