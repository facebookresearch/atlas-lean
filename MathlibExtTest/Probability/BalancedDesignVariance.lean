/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BalancedDesignVariance
import Mathlib.Tactic

/-!
# Four individuals sampled two at a time

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.3, Algorithm 2.24, p. 24, estimates an oracle mean. The
contrast between this clustered subset design and simple random sampling is derived here.
-/

open Finset MathlibExt.Probability.BalancedDesignVariance

namespace MathlibExtTest.BalancedDesignVariance

/-- **Fair but not minimax on two marked individuals.** Draw either pair $01$ or $23$ with
probability one half. Marking $01$ gives risk $1/4$; marking $02$ gives zero. The average
over all six marked pairs is $1/12$, exactly the simple design's risk on each pair.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.5.4, Proposition 3.28, p. 68, assumes pairwise independence.
Here equal first-order inclusion permits nonconstant pair risks, as calculated below. -/
public theorem clusters :
    let L : Finset (Fin 4) := {0, 1}
    let R : Finset (Fin 4) := {2, 3}
    let w (S : Finset (Fin 4)) : ℝ := if S = L ∨ S = R then 1 / 2 else 0
    Fair 2 w ∧ risk 2 w L = 1 / 4 ∧ risk 2 w {0, 2} = 0 ∧
      avg 2 (simple 2) (risk 2 w) = 1 / 12 := by
  intro L R w
  have ev (f : Finset (Fin 4) → ℝ) : avg 2 w f = (f L + f R) / 2 := by
    have he (S) : w S * f S = (if S = L then f L / 2 else 0) + (if S = R then f R / 2 else 0) := by
      have hne : L ≠ R := by decide
      by_cases hl : S = L <;> by_cases hr : S = R <;> simp_all [w] <;> ring
    unfold avg; simp_rw [he, sum_add_distrib]
    simp [show L.card = 2 by decide, show R.card = 2 by decide]; ring
  have hw : Fair 2 w := by
    refine ⟨fun S _ ↦ by dsimp [w]; split_ifs <;> norm_num, ?_, fun i ↦ ?_⟩
    · simpa [avg] using (ev (fun _ ↦ 1))
    · unfold inc; rw [ev]; fin_cases i <;> norm_num [L, R]
  refine ⟨hw, ?_, ?_, ?_⟩
  · rw [risk, ev]; norm_num [L, R]
  · rw [risk, ev]; norm_num [L, R]
  · rw [average (by decide) (by decide) (by decide) hw]; norm_num

end MathlibExtTest.BalancedDesignVariance
