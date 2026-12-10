/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace CSLibExt.MachineLearning.GeneralizationBounds

def squaredLoss {𝒳 : Type*} (f : 𝒳 → ℝ) (z : 𝒳 × ℝ) : ℝ :=
  (f z.1 - z.2) ^ 2

noncomputable def quadraticProcess {𝒳 : Type*} {n : ℕ} [NeZero n]
    (z : Fin n → 𝒳 × ℝ) (f fstar : 𝒳 → ℝ) : ℝ :=
  (1 / n : ℝ) * ∑ i, (f (z i).1 - fstar (z i).1) ^ 2

noncomputable def multiplierProcess {𝒳 : Type*} {n : ℕ} [NeZero n]
    (z : Fin n → 𝒳 × ℝ) (f fstar : 𝒳 → ℝ) : ℝ :=
  (2 / n : ℝ) * ∑ i, (fstar (z i).1 - (z i).2) * (f (z i).1 - fstar (z i).1)

/-- **Quadratic and multiplier decomposition of squared excess risk.** Let `F` be a closed
convex class in `L²(P_X)`, with square-integrable response, and let `fstar ∈ F` be its unique
population squared-risk minimizer. For a nonempty i.i.d. sample with law `P`, every `f ∈ F`
satisfies `empiricalRisk squaredLoss z f - empiricalRisk squaredLoss z fstar =
quadraticProcess z f fstar + multiplierProcess z f fstar`, and `quadraticProcess z f fstar ≥ 0`.
Here `quadraticProcess z f fstar = (1/n) ∑ᵢ (f(Xᵢ) - fstar(Xᵢ))²` and
`multiplierProcess z f fstar = (2/n) ∑ᵢ (fstar(Xᵢ) - Yᵢ) (f(Xᵢ) - fstar(Xᵢ))`.
Predictors are evaluated using the measurable representatives supplied by the `Lp` coercion;
uniqueness is equality in `L²(P_X)`, not pointwise equality of arbitrary representatives.
The identity and nonnegativity hold at every sample outcome.

Source: S. Mendelson, *Learning without concentration*, Journal of the ACM 62(3) (2015),
Article 21, Section 3, Equation (3.1), https://doi.org/10.1145/2699439. The residual convention
is `ξᵢ = fstar(Xᵢ) - Yᵢ`, so the multiplier term has a positive sign. -/
theorem_wanted empiricalRisk_squaredLoss_sub_eq_quadraticProcess_add_multiplierProcess
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {F : Set (Lp ℝ 2 (P.map Prod.fst))}
    (hclosed : IsClosed F) (hconvex : Convex ℝ F)
    (hY : MemLp (fun z : 𝒳 × ℝ => z.2) 2 P)
    {fstar : Lp ℝ 2 (P.map Prod.fst)} (hstar : fstar ∈ F)
    (hmin : ∀ f ∈ F, risk squaredLoss P (fstar : 𝒳 → ℝ) ≤
      risk squaredLoss P (f : 𝒳 → ℝ))
    (hunique : ∀ f ∈ F, risk squaredLoss P (f : 𝒳 → ℝ) =
      risk squaredLoss P (fstar : 𝒳 → ℝ) → f = fstar)
    {n : ℕ} [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin n → Ω → 𝒳 × ℝ} (h_indep : iIndepFun Z μ)
    (hZ : ∀ i, Measurable (Z i)) (hlaw : ∀ i, μ.map (Z i) = P) :
    ∀ f ∈ F, ∀ ω,
      empiricalRisk squaredLoss (fun i => Z i ω) (f : 𝒳 → ℝ) -
          empiricalRisk squaredLoss (fun i => Z i ω) (fstar : 𝒳 → ℝ) =
        quadraticProcess (fun i => Z i ω) f fstar +
          multiplierProcess (fun i => Z i ω) f fstar ∧
      0 ≤ quadraticProcess (fun i => Z i ω) f fstar

end CSLibExt.MachineLearning.GeneralizationBounds
