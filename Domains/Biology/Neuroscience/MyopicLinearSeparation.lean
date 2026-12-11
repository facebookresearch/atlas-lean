/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Regression.LeastSquares
public import MathlibExt.Probability.Moments.CovarianceMatrix
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Myopic control of neural dynamics

The control matches the controlled and target *increments at the same state*, not the distance
from an independently evolving target trajectory. Common additive process noise cancels in this
comparison. For linear increments the posterior covariance contributes an additive constant to
the cost; the remaining optimization is ridge regression at the posterior mean.
-/

@[expose] public section

namespace MyopicControl

open MeasureTheory ProbabilityTheory Matrix Cslib.MachineLearning.LeastSquares

variable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}

/-- **One-step dynamics cost.** For a posterior law `P`, controlled and target increments `F ω u`
and `G ω` in `ℝⁿ` evaluated at the same state, control `u ∈ ℝᵐ` and penalty weight `γ`, the cost
is `E[∑ᵢ (Fᵢ − Gᵢ)²] + γ uᵀu`. A myopic control minimizes this over `u`. The expression uses the
real Bochner integral (zero for a nonintegrable integrand); the model uses a probability measure,
an integrable squared mismatch and `γ > 0`.

Sources: D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology
15(3) (2019), e1006854, Eq. (5). https://doi.org/10.1371/journal.pcbi.1006854 -/
noncomputable def cost (P : Measure Ω) (F : Ω → (Fin m → ℝ) → Fin n → ℝ)
    (G : Ω → Fin n → ℝ) (γ : ℝ) (u : Fin m → ℝ) : ℝ :=
  (∫ ω, ∑ i, (F ω u i - G ω i) ^ 2 ∂P) + γ * (u ⬝ᵥ u)

/-- **Linear myopic feedback.** For real state matrices `A,T` of size `n × n`, an `n × m`
control matrix `B`, state mean `μ` and penalty `γ`, the feedback is
`−(BᵀB + γI)⁻¹ Bᵀ(A − T)μ`. The matrix inverse is zero on singular matrices; `γ > 0` makes
the regularized Gram matrix invertible. The coefficient here is obtained by minimizing Eq. (5).

Sources: D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology
15(3) (2019), e1006854, Theorem 1, Eqs. (5)–(9); normalization derived here from Eq. (5).
https://doi.org/10.1371/journal.pcbi.1006854 -/
noncomputable def linearFeedback (A T : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) (μ : Fin n → ℝ) : Fin m → ℝ :=
  ridgeEstimate B (-((A - T) *ᵥ μ)) γ

/-- **Feedback for the null-control linearization.** Given the null-control and target increments
`f ω,G ω ∈ ℝⁿ` and the `n × m` control Jacobian `B ω` at null control, use `f ω + B ω u` as
the first-order model. Its feedback formula is `−(E[BᵀB] + γI)⁻¹ E[Bᵀ(f − G)]`, with entrywise
expectations under the state belief `P`. This defines the formula, not an exact optimum for the
original nonlinear dynamics. The model uses integrable entries, a probability law and `γ > 0`;
the integral and matrix inverse are totalized by zero outside their respective domains.

Sources: D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology
15(3) (2019), e1006854, Eqs. (10)–(12). https://doi.org/10.1371/journal.pcbi.1006854 -/
noncomputable def linearizedFeedback (P : Measure Ω) (f G : Ω → Fin n → ℝ)
    (B : Ω → Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) : Fin m → ℝ :=
  let gram := Matrix.of fun i j ↦ ∫ ω, ((B ω)ᵀ * B ω) i j ∂P
  let cross := fun i ↦ ∫ ω, ((B ω)ᵀ *ᵥ (f ω - G ω)) i ∂P
  -((gram + γ • 1)⁻¹ *ᵥ cross)

variable {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin n → ℝ}

private theorem mean_row {k : ℕ} (D : Matrix (Fin k) (Fin n) ℝ)
    (hX : ∀ j, Integrable (fun ω ↦ X ω j) P) (i : Fin k) :
    (∫ ω, (D *ᵥ X ω) i ∂P) = (D *ᵥ CDIS.meanVector (fun j ω ↦ X ω j) P) i := by
  change (∫ ω, ∑ j, D i j * X ω j ∂P) = ∑ j, D i j * ∫ ω, X ω j ∂P
  rw [integral_finsetSum _ fun j _ ↦ (hX j).const_mul (D i j)]
  simp only [integral_const_mul]

/-- **Linear cost decomposition.** For a probability law `P`, a state `X ∈ ℝⁿ` with each
coordinate in `L²(P)`, real `n × n` matrices `A,T`, a real `n × m` matrix `B`, any real penalty
`γ` and control `u ∈ ℝᵐ`, let `D = A − T`, `μ = E[X]`, `Σ = Cov(X)`. The one-step cost for
`AX + Bu` against `TX` is `tr(DᵀDΣ) + ‖Dμ + Bu‖² + γ‖u‖²`. The last two terms are the ridge
objective with response `−Dμ`; in particular the squared mean mismatch is retained.

Sources: D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology
15(3) (2019), e1006854, Eqs. (5)–(8); the full constant term is derived here from Eq. (5).
https://doi.org/10.1371/journal.pcbi.1006854 -/
theorem linear_cost_eq (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (A T : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) (u : Fin m → ℝ) :
    let D := A - T
    let μ := CDIS.meanVector (fun i ω ↦ X ω i) P
    let Σ := CDIS.covMatrix (fun i ω ↦ X ω i) P
    cost P (fun ω v ↦ A *ᵥ X ω + B *ᵥ v) (fun ω ↦ T *ᵥ X ω) γ u =
      (Dᵀ * D * Σ).trace + ridge B (-(D *ᵥ μ)) γ u := by
  intro D μ Σ
  let Y (i : Fin n) (ω : Ω) := (D *ᵥ X ω) i
  let b := B *ᵥ u
  have hY (i) : MemLp (Y i) 2 P :=
    memLp_finsetSum _ fun j _ ↦ (hX j).const_mul (D i j)
  have hZ (i) : MemLp (fun ω ↦ Y i ω + b i) 2 P := (hY i).add (memLp_const _)
  have hrow (i) : (∫ ω, (Y i ω + b i) ^ 2 ∂P) =
      D i ⬝ᵥ (Σ *ᵥ D i) + ((D *ᵥ μ) i + b i) ^ 2 := by
    have h := variance_eq_sub (hZ i)
    change variance (fun ω ↦ Y i ω + b i) P = (∫ ω, (Y i ω + b i) ^ 2 ∂P) -
      (∫ ω, Y i ω + b i ∂P) ^ 2 at h
    rw [variance_add_const (hY i).aestronglyMeasurable, integral_add (hY i |>.integrable one_le_two)
      (integrable_const _)] at h
    have hmean : (∫ ω, Y i ω ∂P) = (D *ᵥ μ) i :=
      mean_row D (fun j ↦ (hX j).integrable one_le_two) i
    have hvar : D i ⬝ᵥ (Σ *ᵥ D i) = variance (Y i) P := CDIS.dotProduct_covMatrix_mulVec hX _
    rw [hmean] at h
    rw [hvar]
    simpa using (sub_eq_iff_eq_add.mp h.symm)
  have htrace : (Dᵀ * D * Σ).trace = ∑ i, D i ⬝ᵥ (Σ *ᵥ D i) := by
    rw [← trace_mul_cycle D Σ Dᵀ, Matrix.mul_assoc]
    rfl
  have hdiff (ω : Ω) (i : Fin n) : (A *ᵥ X ω + B *ᵥ u) i - (T *ᵥ X ω) i = Y i ω + b i := by
    simp only [Y, D, b, sub_mulVec, Pi.sub_apply, Pi.add_apply]
    ring
  unfold cost
  simp_rw [hdiff]
  rw [integral_finsetSum _ fun i _ ↦ (hZ i).integrable_sq]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, htrace, ridge, rss_eq_sum, ← add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change ((D *ᵥ μ) i + b i) ^ 2 = (-(D *ᵥ μ) i - b i) ^ 2
  ring

/-- **Separation for linear myopic control.** Under any probability law `P`, let the `n` real
state coordinates be square-integrable. For controlled increment `AX + Bu`, target increment `TX`,
real `n × n` matrices `A,T`, a real `n × m` matrix `B` and `γ > 0`, a control minimizes the
one-step cost over all of `ℝᵐ` if and only if it equals `−(BᵀB + γI)⁻¹Bᵀ(A − T) E[X]`.
Thus the minimizer exists, is unique, and uses the state law only through its mean.

Sources: D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology
15(3) (2019), e1006854, Theorem 1 and Eqs. (5)–(9); the minimizing coefficient is derived here
from Eq. (5). https://doi.org/10.1371/journal.pcbi.1006854 -/
theorem isMinOn_linear_cost_iff (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (A T : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (u : Fin m → ℝ) :
    IsMinOn (cost P (fun ω v ↦ A *ᵥ X ω + B *ᵥ v) (fun ω ↦ T *ᵥ X ω) γ) Set.univ u ↔
      u = linearFeedback A T B γ (CDIS.meanVector (fun i ω ↦ X ω i) P) := by
  rw [isMinOn_univ_iff]
  simp_rw [linear_cost_eq hX A T B γ, add_le_add_iff_left]
  constructor
  · intro h
    exact eq_ridgeEstimate_of_ridge_le B _ hγ (h _)
  · rintro rfl v
    exact ridge_le_ridgeEstimate B _ hγ v

/-- **Constant-Jacobian specialization.** For any probability law `P`, integrable real state
coordinates `X`, real `n × n` matrices `A,T`, a real `n × m` matrix `B` and real `γ`, the
null-control linearization formula with `f = AX`, `G = TX` and constant Jacobian `B` equals the
linear feedback at `E[X]`. This identity of totalized formulas does not require `γ > 0`.

Sources: D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology
15(3) (2019), e1006854, Eqs. (5)–(12); specialization derived here.
https://doi.org/10.1371/journal.pcbi.1006854 -/
theorem linearizedFeedback_linear (hX : ∀ i, Integrable (fun ω ↦ X ω i) P)
    (A T : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (γ : ℝ) :
    linearizedFeedback P (fun ω ↦ A *ᵥ X ω) (fun ω ↦ T *ᵥ X ω) (fun _ ↦ B) γ =
      linearFeedback A T B γ (CDIS.meanVector (fun i ω ↦ X ω i) P) := by
  have hg : (Matrix.of fun i j ↦ ∫ _ : Ω, (Bᵀ * B) i j ∂P) = Bᵀ * B := by ext; simp
  have hc : (fun i ↦ ∫ ω, (Bᵀ *ᵥ (A *ᵥ X ω - T *ᵥ X ω)) i ∂P) =
      Bᵀ *ᵥ ((A - T) *ᵥ CDIS.meanVector (fun i ω ↦ X ω i) P) := by
    funext i
    simp only [← sub_mulVec, mulVec_mulVec]
    exact mean_row _ hX i
  simp only [linearizedFeedback, linearFeedback, ridgeEstimate, hg, hc, mulVec_neg]

end MyopicControl
