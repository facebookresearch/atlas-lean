/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BrierLoss

/-!
# The quadratic (Brier) scoring rule is strictly proper

The quadratic scoring rule `S(p, ω) = 2 p(ω) - ∑ p(ω')²` is twice the library's `quadraticRule`,
and the Brier score is `S - 1`; both are strictly proper by `quadraticRule_isStrictlyProper` and
`IsStrictlyProper.affine`. On the probability simplex `S` takes values in `[-1, 1]`: the sum of
squares is at least `p(ω)²` and at most `∑ p(ω') = 1`.

Source: G. W. Brier, "Verification of forecasts expressed in terms of probability", Monthly
Weather Review, 1950; T. Gneiting and A. E. Raftery, "Strictly proper scoring rules, prediction,
and estimation", Journal of the American Statistical Association, 2007.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ProperScoring

open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff)

/-- **The quadratic (Brier) scoring rule is strictly proper.** On a finite outcome set `X`:

1. the quadratic scoring rule `S(p, ω) = 2 p(ω) - ∑ ω', p(ω')²` is strictly proper;
2. the Brier score `-∑ ω', (p(ω') - [ω' = ω])²` is strictly proper;
3. for every probability vector `p` and outcome `ω`, `-1 ≤ S(p, ω) ≤ 1`; and
4. for all reals `a` and `b > 0`, the rule `a + b S` is strictly proper, and its values at
   probability vectors lie in `[a - b, a + b]`.

Source: G. W. Brier, "Verification of forecasts expressed in terms of probability", Monthly
Weather Review, 1950; T. Gneiting and A. E. Raftery, "Strictly proper scoring rules, prediction,
and estimation", Journal of the American Statistical Association, 2007. -/
theorem quadraticScore_isStrictlyProper (X : Type*) [Fintype X] [DecidableEq X] :
    IsStrictlyProper X (fun p ω => 2 * p ω - ∑ ω', p ω' ^ 2) ∧
      IsStrictlyProper X (fun p ω => -∑ ω', (p ω' - if ω' = ω then 1 else 0) ^ 2) ∧
      (∀ p : X → ℝ, IsSimplex p → ∀ ω,
        -1 ≤ 2 * p ω - ∑ ω', p ω' ^ 2 ∧ 2 * p ω - ∑ ω', p ω' ^ 2 ≤ 1) ∧
      ∀ a b : ℝ, 0 < b →
        IsStrictlyProper X (fun p ω => a + b * (2 * p ω - ∑ ω', p ω' ^ 2)) ∧
          ∀ p : X → ℝ, IsSimplex p → ∀ ω,
            a - b ≤ a + b * (2 * p ω - ∑ ω', p ω' ^ 2) ∧
              a + b * (2 * p ω - ∑ ω', p ω' ^ 2) ≤ a + b := by
  have h1 : IsStrictlyProper X (fun p ω => 2 * p ω - ∑ ω', p ω' ^ 2) := by
    have e : (fun p ω => 2 * p ω - ∑ ω', p ω' ^ 2) =
        fun (r : X → ℝ) i => 2 * quadraticRule X r i + (fun _ => (0 : ℝ)) i := by
      funext r i
      simp only [quadraticRule]
      ring
    rw [e]
    exact (quadraticRule_isStrictlyProper X).affine two_pos _
  have h3 : ∀ p : X → ℝ, IsSimplex p → ∀ ω,
      -1 ≤ 2 * p ω - ∑ ω', p ω' ^ 2 ∧ 2 * p ω - ∑ ω', p ω' ^ 2 ≤ 1 := by
    intro p hp ω
    obtain ⟨hnn, hsum⟩ := (isSimplex_iff p).mp hp
    have hle1 : ∀ i, p i ≤ 1 := fun i =>
      hsum ▸ Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    have hsq_le : ∑ ω', p ω' ^ 2 ≤ 1 := by
      calc ∑ ω', p ω' ^ 2 ≤ ∑ ω', p ω' :=
            Finset.sum_le_sum fun i _ => by nlinarith [hnn i, hle1 i]
        _ = 1 := hsum
    have hsq_ge : p ω ^ 2 ≤ ∑ ω', p ω' ^ 2 :=
      Finset.single_le_sum (f := fun i => p i ^ 2) (fun j _ => sq_nonneg (p j))
        (Finset.mem_univ ω)
    constructor
    · nlinarith [hnn ω]
    · nlinarith [sq_nonneg (p ω - 1)]
  refine ⟨h1, isStrictlyProper_neg_brierLoss X, h3, fun a b hb => ⟨?_, fun p hp ω => ?_⟩⟩
  · have e : (fun p ω => a + b * (2 * p ω - ∑ ω', p ω' ^ 2)) =
        fun (r : X → ℝ) i => b * (2 * r i - ∑ ω', r ω' ^ 2) + (fun _ => a) i := by
      funext r i
      ring
    rw [e]
    exact h1.affine hb _
  · obtain ⟨hlo, hhi⟩ := h3 p hp ω
    constructor <;> nlinarith

end MathlibExt.GameTheory.ProperScoring
