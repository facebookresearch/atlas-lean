/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.SelectedCovarianceBlocksWanted

open MeasureTheory ProbabilityTheory Matrix
open WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted
open scoped ENNReal

/-- **Selected covariance blocks under linear regression selection.** Let `μ` be a probability
measure, let the measurable vectors `X` and `E` be independent under `μ`, and suppose every
coordinate of `E` is square-integrable under `μ`. For `Y = response a B X E = a + B X + E`,
select by a measurable density `w(X)` of integral one, giving `ν = selectedMeasure μ X w`.
If every coordinate of `X` is square-integrable under `ν`, then
`Cov_ν(X_i, Y_j) = ∑ k, Cov_ν(X_i, X_k) B_jk` and
`Cov_ν(Y_i, Y_j) = ∑ k, ∑ l, B_ik Cov_ν(X_k, X_l) B_jl + Cov_μ(E_i, E_j)`.

Sources: A. C. Aitken, "Note on selection from a multivariate normal population",
Proc. Edinburgh Math. Soc. (2) 4 (1935), 106–110, p. 109, equation (7)
(received and read in 1934), https://doi.org/10.1017/S0013091500008063;
D. N. Lawley, "A note on Karl Pearson's selection formulae",
Proc. R. Soc. Edinburgh A 62 (1944), 28–30 (cited as 1943),
https://doi.org/10.1017/S0080454100006385. -/
public theorem_wanted covariance_response_selected {Ω : Type*} [MeasurableSpace Ω]
    {p q : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Fin p → ℝ) (E : Ω → Fin q → ℝ)
    (a : Fin q → ℝ) (B : Matrix (Fin q) (Fin p) ℝ)
    (w : (Fin p → ℝ) → ℝ≥0∞)
    (hX : Measurable X) (hE : Measurable E) (hind : IndepFun X E μ)
    (hE2 : ∀ j : Fin q, MemLp (fun ω => E ω j) 2 μ)
    (hw : Measurable w) (hnorm : ∫⁻ ω, w (X ω) ∂μ = 1)
    (hX2 : ∀ i : Fin p, MemLp (fun ω => X ω i) 2 (selectedMeasure μ X w)) :
    let ν := selectedMeasure μ X w
    (∀ (i : Fin p) (j : Fin q),
      covariance (fun ω => X ω i) (fun ω => response a B X E ω j) ν =
        ∑ k : Fin p, covariance (fun ω => X ω i) (fun ω => X ω k) ν * B j k) ∧
    (∀ (i j : Fin q),
      covariance (fun ω => response a B X E ω i) (fun ω => response a B X E ω j) ν =
        (∑ k : Fin p, ∑ l : Fin p,
          B i k * covariance (fun ω => X ω k) (fun ω => X ω l) ν * B j l) +
        covariance (fun ω => E ω i) (fun ω => E ω j) μ)

end WantedExt.Biology.StatisticalGenetics.SelectedCovarianceBlocksWanted
