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

end CslibTest.Algorithms.StableBucketRankings
