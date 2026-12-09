/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.LogisticRegression

namespace MathlibExt.Probability.Statistics.LogisticRegression

/-- **Logistic loss has no minimizer on separable data.** For a finite nonempty sample
with real features and labels in `{-1, 1}`, strict linear separability implies that the
summed unregularized logistic loss has infimum zero over all real weights and no minimizer.

The labels are converted to `0/1` by `(y i + 1) / 2`. By
`logisticNLL_eq_sum_margin_loss`, the objective below is exactly
`∑ i, log (1 + exp (-(y i * ⟨w, x i⟩)))`. Nonemptiness is explicit because the empty
sample has constant zero loss and every weight is a minimizer.

Source: D. Soudry, E. Hoffer, M. S. Nacson, S. Gunasekar and N. Srebro,
*The implicit bias of gradient descent on separable data*, JMLR 19 (2018), §2. -/
public theorem_wanted logisticNLL_infimum_zero_not_attained_of_signed_separable
    {n d : ℕ} [Nonempty (Fin n)] (x : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1)
    (hsep : ∃ wstar : Fin d → ℝ, ∀ i, 0 < y i * (x.mulVec wstar) i) :
    let L := logisticNLL x (fun i => (y i + 1) / 2)
    sInf (Set.range L) = 0 ∧ ¬ ∃ w : Fin d → ℝ, IsMinOn L Set.univ w

end MathlibExt.Probability.Statistics.LogisticRegression
