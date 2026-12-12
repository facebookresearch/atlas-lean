/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.LeastSquaresMinimizers
public import MathlibExt.Probability.Statistics.LinearModel.RidgeSmoother
public import MathlibExt.Probability.Statistics.LinearModel.Sampling
public import MathlibExt.Probability.Statistics.LinearModel.WeightedLasso
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Two-stage penalized least squares for a gene regulatory equation

The rows of `X` (genotypes) and `Y` (expression) are the same individuals. In the structural
system `Y = Y Γ + X Ψ + ε`, the coefficient of gene `k` in its own equation is zero; its
remaining coefficients are indexed by `{j // j ≠ k}`. Only the known cis columns `S` enter as
nuisance regressors. The deterministic estimator needs neither acyclicity nor a noise law.
Disjoint, nonempty cis sets and stochastic assumptions in the paper concern identification and
large-sample inference, not evaluation of the finite-sample objective.

The ridge parameters may be selected separately from `RidgeRegression.gcvTuning`. The second
stage takes the adaptive weights and the penalty multiplier as inputs. No claim about the
sampling law, selection consistency or optimality of the tuning procedure is made here.
-/

@[expose] public section

namespace GeneRegulatoryNetwork.TwoStage

open Matrix MathlibExt.Probability.Statistics.LinearModel Cslib.MachineLearning.LeastSquares

variable {n p q : ℕ} (X : Matrix (Fin n) (Fin q) ℝ) (Y : Matrix (Fin n) (Fin p) ℝ)
    (k : Fin p) (S : Finset (Fin q)) (τ : Fin p → ℝ)

/-- Given finite genotype and expression matrices with common individuals, target `k` and
per-gene tunings `τ`, the regulator design has column `X π̂ⱼ` for every `j ≠ k`, where
`π̂ⱼ = (Xᵀ X + τⱼ I)⁻¹ Xᵀ Yⱼ`. Singular inverses are zero. The paper takes positive tunings;
zero is also allowed here for comparison with ordinary two-stage least squares.

Sources: Chen, Ren, Zhang and Zhang, *A Two-Stage Penalized Least Squares Method for Constructing
Large Systems of Structural Equations*, JMLR 19 (2018), §4.1, (6) and the following display. -/
noncomputable def fittedRegulators : Matrix (Fin n) {j : Fin p // j ≠ k} ℝ :=
  Matrix.of fun i j => (X *ᵥ ridgeEstimate X (fun r => Y r j.1) (τ j.1)) i

/-- For finite genotype and expression data, any target `k`, any per-gene tuning, and any
other gene `j`, its fitted regulator column is the ridge smoother `P_{τⱼ}` applied to `Yⱼ`.
The inverse is zero in singular cases; positive tuning is the case in the paper.

Sources: Chen, Ren, Zhang and Zhang, JMLR 19 (2018), §4.1, prediction following (6). -/
theorem fittedRegulators_col (j : {j : Fin p // j ≠ k}) :
    (fun i => fittedRegulators X Y k τ i j) =
      RidgeRegression.smoother X (τ j.1) *ᵥ (fun i => Y i j.1) := by
  change X *ᵥ ridgeEstimate X _ _ = _
  simp only [ridgeEstimate, RidgeRegression.smoother, mulVec_mulVec, Matrix.mul_assoc]

/-- For a target gene `k`, its other genes' nonzero pilot coefficients, and an exponent `δ`, the
normalized adaptive weights are `|pilotⱼ|^(−δ)`. The adaptive lasso takes `δ > 0`; a common
positive proportionality factor can be absorbed into the penalty multiplier. Using nonzero
pilots excludes an undefined inverse weight without replacing it by a zero penalty.

Sources: Chen, Ren, Zhang and Zhang, JMLR 19 (2018), §4.1, paragraph following (8). -/
noncomputable def adaptiveWeights (pilot : {j : Fin p // j ≠ k} → ℝˣ) (δ : ℝ) :
    {j : Fin p // j ≠ k} → ℝ := fun j => |(pilot j : ℝ)| ^ (-δ)

/-- Given a finite genotype matrix and the target's cis-marker set `S`, its cis design consists
of exactly the columns in `S`, on the original sample rows. An empty `S` gives zero columns.

Sources: Chen, Ren, Zhang and Zhang, JMLR 19 (2018), §2, (4). -/
def cisDesign : Matrix (Fin n) S ℝ := X.submatrix id Subtype.val

/-- For finite genotype and expression data, a target `k` with cis set `S`, tunings `τ`,
penalty `λ` and weights `ω`, the stage-two loss at `γ` is
`½ ‖Hₖ Yₖ − Hₖ Ẑ₋ₖ γ‖₂² + λ ∑ⱼ ωⱼ |γⱼ|`. Here `Ẑ₋ₖ` is the first-stage design and
`Hₖ = I − C (Cᵀ C)⁻¹ Cᵀ` for the cis design `C`. The inverse is zero on singular matrices;
when `Cᵀ C` is invertible this is the residual projection in the paper.

Sources: Chen, Ren, Zhang and Zhang, JMLR 19 (2018), §4.1, (6)–(8). -/
noncomputable def objective (lam : ℝ) (ω : {j : Fin p // j ≠ k} → ℝ) :
    ({j : Fin p // j ≠ k} → ℝ) → ℝ :=
  let H := residualMatrix (cisDesign X S)
  WeightedLasso.loss (H * fittedRegulators X Y k τ) (H *ᵥ (fun i => Y i k)) (lam • ω)

/-- For finite paired genotype and expression data, a target, cis markers, first-stage
tunings, second-stage multiplier and weights, the two-stage estimates are all coefficients
minimizing the residualized weighted lasso over the other genes. With `C` the target's cis
design, the paper's projection off `C` requires an invertible `Cᵀ C`; otherwise the inverse
is zero and the residual matrix is the identity. The weights are supplied; the paper derives
adaptive weights from a `√n`-consistent pilot, a sampling property not needed to evaluate this
finite-sample loss. No tie-breaking is imposed.

Sources: Chen, Ren, Zhang and Zhang, JMLR 19 (2018), §4.1, (6)–(8). -/
noncomputable def estimates (lam : ℝ) (ω : {j : Fin p // j ≠ k} → ℝ) :
    Set ({j : Fin p // j ≠ k} → ℝ) :=
  {γ | IsMinOn (objective X Y k S τ lam ω) Set.univ γ}

/-- For finite paired data, target `k`, cis set `S` with invertible Gram matrix, arbitrary
tunings, multiplier, weights and coefficients, the residualized squared loss equals
`½ rᵀ Hₖ r + λ ∑ⱼ ωⱼ |γⱼ|`, with `r = Yₖ − Ẑ₋ₖ γ`.

Sources: Chen, Ren, Zhang and Zhang, JMLR 19 (2018), §4.1, (8) and its residualized form. -/
theorem objective_eq_quadratic (hS : IsUnit ((cisDesign X S)ᵀ * cisDesign X S))
    (lam : ℝ) (ω γ : {j : Fin p // j ≠ k} → ℝ) :
    let r := (fun i => Y i k) - fittedRegulators X Y k τ *ᵥ γ
    objective X Y k S τ lam ω γ = (r ⬝ᵥ residualMatrix (cisDesign X S) *ᵥ r) / 2 +
      lam * ∑ j, ω j * |γ j| := by
  intro r
  let H := residualMatrix (cisDesign X S)
  have he : (H *ᵥ r) ⬝ᵥ (H *ᵥ r) = r ⬝ᵥ H *ᵥ r := by
    have h := rss_eq_dotProduct_residualMatrix hS 0 r
    simpa only [sub_mulVec_olsEstimator, mulVec_zero, zero_add] using h
  have hv : H *ᵥ (fun i => Y i k) - (H * fittedRegulators X Y k τ) *ᵥ γ = H *ᵥ r := by
    rw [← mulVec_mulVec, ← mulVec_sub]
  change (∑ i, ((H *ᵥ (fun i => Y i k)) i - ((H * fittedRegulators X Y k τ) *ᵥ γ) i) ^ 2) / 2 +
    ∑ j, (lam • ω) j * |γ j| = _
  have hd := congrArg (fun v : Fin n → ℝ => v ⬝ᵥ v) hv
  simp only [dotProduct, Pi.sub_apply, ← sq] at hd
  rw [hd, ← he]
  simp only [dotProduct, ← sq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- For finite paired data, any target, cis set and first-stage tunings, a nonnegative
multiplier and nonnegative adaptive weights give a convex stage-two objective.

Sources: Chen, Ren, Zhang and Zhang, JMLR 19 (2018), §4.1, paragraph following (8). -/
theorem convexOn_objective {lam : ℝ} (hlam : 0 ≤ lam) {ω : {j : Fin p // j ≠ k} → ℝ}
    (hω : ∀ j, 0 ≤ ω j) : ConvexOn ℝ Set.univ (objective X Y k S τ lam ω) :=
  WeightedLasso.convexOn_loss _ _ (fun j => mul_nonneg hlam (hω j))

/-- For finite paired data, any target, cis set and tunings, positive multiplier and weights,
and injective multiplication by the residualized fitted regulator matrix, there is exactly one
two-stage estimate. Convexity alone does not ensure unique regulatory coefficients.

Sources: derived here from Chen, Ren, Zhang and Zhang, JMLR 19 (2018), §4.1, (8). -/
theorem existsUnique_estimate {lam : ℝ} (hlam : 0 < lam) {ω : {j : Fin p // j ≠ k} → ℝ}
    (hω : ∀ j, 0 < ω j)
    (hinj : Function.Injective (residualMatrix (cisDesign X S) * fittedRegulators X Y k τ).mulVec) :
    ∃! γ, γ ∈ estimates X Y k S τ lam ω := by
  have hc (j) : 0 < (lam • ω) j := mul_pos hlam (hω j)
  obtain ⟨γ, hγ⟩ := WeightedLasso.exists_minimizer
    (residualMatrix (cisDesign X S) * fittedRegulators X Y k τ)
    (residualMatrix (cisDesign X S) *ᵥ (fun i => Y i k)) hc
  refine ⟨γ, hγ, fun z hz => ?_⟩
  exact (WeightedLasso.strictConvexOn_loss hinj _ fun j => (hc j).le).eq_of_isMinOn hz hγ
    (Set.mem_univ z) (Set.mem_univ γ)

/-- For finite paired data, target `k`, invertible cis Gram matrix and any first-stage tunings
and weights, suppose the target expression is exactly the fitted regulator signal at `γ₀` plus
a cis signal `C ψ`. At zero second-stage penalty the estimates are exactly those `γ` with the
same residualized regulator fit as `γ₀`. In particular an injective residualized design
identifies `γ₀`, while the equivalence itself needs no such rank assumption.

Sources: derived here as the noiseless, zero-penalty specialization of Chen, Ren, Zhang and
Zhang, JMLR 19 (2018), §4.1, (7)–(8). -/
theorem mem_estimates_zero_iff (hS : IsUnit ((cisDesign X S)ᵀ * cisDesign X S))
    (ω γ₀ γ : {j : Fin p // j ≠ k} → ℝ) (ψ : S → ℝ)
    (hy : (fun i => Y i k) = fittedRegulators X Y k τ *ᵥ γ₀ + cisDesign X S *ᵥ ψ) :
    γ ∈ estimates X Y k S τ 0 ω ↔
      (residualMatrix (cisDesign X S) * fittedRegulators X Y k τ) *ᵥ γ =
      (residualMatrix (cisDesign X S) * fittedRegulators X Y k τ) *ᵥ γ₀ := by
  change IsMinOn (WeightedLasso.loss _ _ ((0 : ℝ) • ω)) Set.univ γ ↔ _
  rw [zero_smul, hy, add_comm (fittedRegulators X Y k τ *ᵥ γ₀), residualMatrix_mulVec_add hS,
    mulVec_mulVec]
  exact WeightedLasso.isMinOn_zero_iff _ _ _

/-- For finite paired data and a fixed target, if every other expression column equals `X βⱼ`
and the full genotype Gram matrix is invertible, zero first-stage tuning returns the observed
regulator columns exactly. No assumption on the target's expression is needed.

Sources: derived here at zero tuning from Chen, Ren, Zhang and Zhang, JMLR 19 (2018), §4.1, (6). -/
theorem fittedRegulators_zero_eq (hX : IsUnit (Xᵀ * X))
    (β : {j : Fin p // j ≠ k} → Fin q → ℝ)
    (hY : ∀ j : {j : Fin p // j ≠ k}, (fun i => Y i j.1) = X *ᵥ β j) :
    fittedRegulators X Y k 0 = Y.submatrix id Subtype.val := by
  ext i j
  have h := fittedRegulators_col X Y k 0 j
  rw [hY j] at h
  exact (congrFun h i).trans ((congrFun (RidgeRegression.smoother_zero_fit hX (β j)) i).trans
    (congrFun (hY j).symm i))

/-- For finite paired data, target `k`, cis set `S`, positive exponent `δ` and multiplier `λ`,
and nonzero pilot coefficients for the other genes, the tuned estimates comprise all `γ`
obtained by choosing a positive GCV minimizer for each expression column and minimizing (8)
with weights `|pilotⱼ|^(−δ)`. The paper uses a `√n`-consistent pilot; here its nonzero
coefficients are inputs, with no claim about their sampling behavior. For cis design `C`,
the residual matrix projects off the cis columns when `Cᵀ C` is invertible; for a singular
Gram matrix it is the identity. Ties are retained; if a gene has no GCV minimizer the set is
empty. The multiplier is supplied, not chosen here by a particular cross-validation split.

Sources: Chen, Ren, Zhang and Zhang, JMLR 19 (2018), §§4.1–4.2, (6)–(8) and the GCV display. -/
noncomputable def gcvAdaptiveEstimates (pilot : {j : Fin p // j ≠ k} → ℝˣ)
    (δ lam : {t : ℝ // 0 < t}) : Set ({j : Fin p // j ≠ k} → ℝ) :=
  {γ | ∃ t : Fin p → ℝ, (∀ j, t j ∈ RidgeRegression.gcvTuning X (fun i => Y i j)) ∧
    γ ∈ estimates X Y k S t lam (adaptiveWeights k pilot δ)}

/-- For finite paired data, a target, cis set, first-stage tunings and any weights, put
`A = Hₖ Ẑ₋ₖ`. If multiplication by `A` is injective, zero second-stage penalty gives the
singleton `{(Aᵀ A)⁻¹ Aᵀ Hₖ Yₖ}` even for a response with nonzero fitting error. No claim that
`Hₖ` projects off a singular cis design is needed for this algebraic identity.

Sources: derived here from the partial regression in Chen, Ren, Zhang and Zhang, JMLR 19 (2018),
§§3–4.1, (5)–(8), by setting the second-stage multiplier to zero. -/
theorem estimates_zero_eq_singleton (ω : {j : Fin p // j ≠ k} → ℝ)
    (hinj : Function.Injective (residualMatrix (cisDesign X S) * fittedRegulators X Y k τ).mulVec) :
    let H := residualMatrix (cisDesign X S)
    let A := H * fittedRegulators X Y k τ
    estimates X Y k S τ 0 ω = {((Aᵀ * A)⁻¹ * Aᵀ) *ᵥ (H *ᵥ fun i => Y i k)} := by
  intro H A
  let v := H *ᵥ (fun i => Y i k)
  rw [← rssMinimizers_eq_singleton_of_injective A v hinj]
  ext γ
  change IsMinOn (WeightedLasso.loss A v ((0 : ℝ) • ω)) Set.univ γ ↔
    ∀ z, rss A v γ ≤ rss A v z
  simp [isMinOn_iff, WeightedLasso.loss, rss_eq_sum,
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]

end GeneRegulatoryNetwork.TwoStage
