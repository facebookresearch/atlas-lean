/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.StrongTetherObstacleDensity
public import MathlibExt.Analysis.Fourier.OrnsteinUhlenbeckUniqueness
public import MathlibExt.Analysis.PDE.GaussianSmoothing
public import MathlibExt.Analysis.PDE.HeatKernel
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Expand

/-!
# Quasi-static obstacle density under strong tethers

This module proves `strong_tether_obstacle_density` for the model of
`Domains.Biology.PatternFormation.StrongTetherObstacleDensity`, and defines the hypotheses
`BoundedSmooth`, `IsCoefficientHierarchy`, `IsObstacleModel` and `HasStrongTetherExpansion` of its
statement.

* The tether equations for `f₀`, `f₁` and `f₂` have unique Schwartz solutions of prescribed mass
  (`MathlibExt.Analysis.Fourier.OrnsteinUhlenbeck.eq_zero_of_ou_real`). This gives
  `f₀ = M_δ(x - y)`, the stated `f₁`, and `f₂ = M_δ(x - y) g₂(x)`, where `g₂` is quadratic in
  `V = -r̄/η` plus a Mehler integral `P` with `δ ΔP - ∇P · (x - y) = δ (U - (M_δ ⋆ U)(y))` for
  `U = ∂ₜ V`.
* The anchor integrals `∫ fⱼ dy` follow from the Gaussian semigroup of
  `MathlibExt.Analysis.PDE.GaussianSmoothing`. Its Taylor bounds give `∫ f₁ dy → Δr̄/η` and
  `∫ f₂ dy = N(r̄)/η² - ∂ₜΔr̄/η + O(δ)` as `δ → 0⁺`.
* `det (I + (γ/η) H) = 1 + (γ/η) tr H + (γ/η)² ((tr H)² - tr (H²))/2 + O(γ³)`, from the coefficients
  of `det (1 + X M)`.
-/

@[expose] public section

namespace WantedExt.Biology.StrongTetherObstacleDensityWanted

open MeasureTheory Filter Real
open scoped BigOperators Convolution Topology ContDiff RealInnerProductSpace
open MathlibExt.Analysis.PDE.GaussianSmoothing MathlibExt.Analysis.Fourier.OrnsteinUhlenbeck
open MathlibExt.Analysis.PDE.HeatKernel

variable {n : ℕ}

open Laplacian

/-- A smooth field with bounded derivatives of every order on space-time. -/
def BoundedSmooth {n : ℕ} (r : Space n → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : Space n × ℝ => r p.1 p.2) ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ p : Space n × ℝ,
      ‖iteratedFDeriv ℝ k (fun q : Space n × ℝ => r q.1 q.2) p‖ ≤ C

/-- For every `δ > 0`: `F₀, F₁, F₂` jointly smooth, Schwartz in `x` and in `y`, `∫ F₀ dx = 1`,
`∫ F₁ dx = ∫ F₂ dx = 0`, `A_y F₀ = 0`, `A_y F₁ = ∂ₜF₀ + ∇ₓ·(ṽF₀)`, `A_y F₂ = ∂ₜF₁ + ∇ₓ·(ṽF₁)`,
`A_y u = ∇ₓ·((x - y)u + δ∇ₓu)`, `ṽ = -(1/η)∇ₓ r`. -/
def IsCoefficientHierarchy {n : ℕ} (η : ℝ) (r : Space n → ℝ → ℝ)
    (F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    (∀ j : Fin 3,
      ContDiff ℝ ∞ (fun p : Space n × Space n × ℝ => F δ j p.1 p.2.1 p.2.2)) ∧
    (∀ (j : Fin 3) (y : Space n) (t : ℝ),
      ∃ u : SchwartzMap (Space n) ℝ, ∀ x, u x = F δ j x y t) ∧
    (∀ (j : Fin 3) (x : Space n) (t : ℝ),
      ∃ u : SchwartzMap (Space n) ℝ, ∀ y, u y = F δ j x y t) ∧
    (∀ (j : Fin 3) (y : Space n) (t : ℝ),
      (∫ x, F δ j x y t) = if j = 0 then 1 else 0) ∧
    (∀ (x y : Space n) (t : ℝ),
      tetherOperator δ (F δ 0) x y t = 0 ∧
      tetherOperator δ (F δ 1) x y t = transportOperator η r (F δ 0) x y t ∧
      tetherOperator δ (F δ 2) x y t = transportOperator η r (F δ 1) x y t)

/-- For all `γ, δ > 0`, `f` is smooth, `≥ 0`, integrable in `x` with `∫ f dx = 1`, integrable in
`y`, and `∂ₜf + ∇ₓ·(ṽf) = γ⁻¹∇ₓ·((x - y)f + δ∇ₓf)`, `ṽ = -(1/η)∇ₓ r`. -/
def IsObstacleModel {n : ℕ} (η : ℝ) (r : Space n → ℝ → ℝ)
    (f : ℝ → ℝ → Space n → Space n → ℝ → ℝ) : Prop :=
  ∀ γ δ : ℝ, 0 < γ → 0 < δ →
    ContDiff ℝ ∞ (fun p : Space n × Space n × ℝ => f γ δ p.1 p.2.1 p.2.2) ∧
    (∀ (x y : Space n) (t : ℝ), 0 ≤ f γ δ x y t) ∧
    (∀ (y : Space n) (t : ℝ), Integrable (fun x => f γ δ x y t) ∧
      (∫ x, f γ δ x y t) = 1) ∧
    (∀ (x : Space n) (t : ℝ), Integrable (fun y => f γ δ x y t)) ∧
    (∀ (x y : Space n) (t : ℝ),
      transportOperator η r (f γ δ) x y t = γ⁻¹ * tetherOperator δ (f γ δ) x y t)

/-- For `δ > 0`, all `x, y, t`: `f - (F₀ + γF₁ + γ²F₂) = O(γ³)` as `γ → 0⁺`; for all `x, t`, some
`C`, `ε > 0`: for `0 < γ, δ < ε` it is integrable in `y` and `|∫ it dy| ≤ Cγ³`. -/
def HasStrongTetherExpansion {n : ℕ}
    (f : ℝ → ℝ → Space n → Space n → ℝ → ℝ)
    (F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ) : Prop :=
  (∀ (δ : ℝ), 0 < δ → ∀ (x y : Space n) (t : ℝ),
    Asymptotics.IsBigO (𝓝[Set.Ioi 0] 0)
      (fun γ => expansionRemainder f F γ δ x y t) (fun γ : ℝ => γ ^ 3)) ∧
  (∀ (x : Space n) (t : ℝ), ∃ C ε : ℝ, 0 < ε ∧
    ∀ γ δ : ℝ, 0 < γ → γ < ε → 0 < δ → δ < ε →
      Integrable (fun y => expansionRemainder f F γ δ x y t) ∧
      ‖∫ y, expansionRemainder f F γ δ x y t‖ ≤ C * γ ^ 3)

/-- The standard orthonormal basis of `Space n`. -/
private noncomputable abbrev sb (n : ℕ) : OrthonormalBasis (Fin n) ℝ (Space n) :=
  EuclideanSpace.basisFun (Fin n) ℝ

private lemma finrank_space (n : ℕ) : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin

/-! ### The Maxwellian -/

private lemma maxwellian_eq {δ : ℝ} (hδ : 0 < δ) (z : Space n) :
    maxwellian n δ z = (2 * π * δ) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * δ)) := by
  unfold maxwellian
  simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, Real.coe_toNNReal _ hδ.le]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- The Maxwellian of variance `δ` is the heat kernel at time `δ / 2`. -/
private lemma maxwellian_eq_heatKernel {δ : ℝ} (hδ : 0 < δ) :
    maxwellian n δ = heatKernel (Space n) (δ / 2) := by
  ext z
  rw [maxwellian_eq hδ]
  simp only [heatKernel, finrank_space]
  rw [show 4 * π * (δ / 2) = 2 * π * δ by ring, show 4 * (δ / 2) = 2 * δ by ring]

private lemma maxwellian_nonneg {δ : ℝ} (hδ : 0 < δ) (z : Space n) : 0 ≤ maxwellian n δ z := by
  rw [maxwellian_eq hδ]; positivity

/-- Convolution with the Maxwellian is Gaussian smoothing. -/
private lemma maxwellian_convolution {δ : ℝ} (hδ : 0 < δ) {g : Space n → ℝ} (hg : Continuous g)
    (x : Space n) : (maxwellian n δ ⋆ g) x = heat δ g x := by
  have h := integral_heatKernel_mul_sub (V := Space n) (t := δ / 2) (by positivity) hg x
  rw [show 2 * (δ / 2) = δ by ring] at h
  rw [convolution_def, maxwellian_eq_heatKernel hδ, ← h]
  rfl

/-! ### The two operators in coordinates -/

/-- The Laplacian written in the orthonormal basis `b`. -/
private noncomputable def lapB {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (Space n))
    (f : Space n → ℝ) (z : Space n) : ℝ :=
  ∑ i, fderiv ℝ (fun z => fderiv ℝ f z (b i)) z (b i)

/-- Mathlib's Laplacian agrees with the coordinate Laplacian. -/
private lemma laplacian_eq_lapB {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) (x : Space n) :
    Δ f x = lapB (sb n) f x :=
  laplacian_eq_sum_fderiv (sb n) hf x

private lemma lapB_eq_lap {f : Space n → ℝ} (hf : BddSmooth f) : Δ f = lapB (sb n) f :=
  funext fun x => laplacian_eq_lapB (contDiff_infty.1 hf.1 2) x

private lemma bddSmooth_lapB {f : Space n → ℝ} (hf : BddSmooth f) : BddSmooth (lapB (sb n) f) := by
  rw [← lapB_eq_lap hf]
  exact hf.laplacian

/-! The bounds of `MathlibExt.Analysis.PDE.GaussianSmoothing` with the coordinate Laplacian. -/

private lemma abs_heat_sub_le_B {f : Space n → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |lapB (sb n) f z| ≤ K) {s : ℝ} (hs : 0 ≤ s) (x : Space n) :
    |heat s f x - f x| ≤ K / 2 * s :=
  hf.abs_heat_sub_le (by rw [lapB_eq_lap hf]; exact hK) hs x

private lemma abs_heat_sub_sub_le_B {f : Space n → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |lapB (sb n) (lapB (sb n) f) z| ≤ K) {s : ℝ} (hs : 0 ≤ s) (x : Space n) :
    |heat s f x - f x - s / 2 * lapB (sb n) f x| ≤ K / 4 * s ^ 2 := by
  have h := hf.abs_heat_sub_sub_le (K := K)
    (by rw [lapB_eq_lap hf, lapB_eq_lap (bddSmooth_lapB hf)]; exact hK) hs x
  rwa [lapB_eq_lap hf] at h

private lemma abs_heat_sub_sub_sub_le_B {f : Space n → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |lapB (sb n) (lapB (sb n) (lapB (sb n) f)) z| ≤ K) {s : ℝ} (hs : 0 ≤ s)
    (x : Space n) :
    |heat s f x - f x - s / 2 * lapB (sb n) f x - s ^ 2 / 8 * lapB (sb n) (lapB (sb n) f) x| ≤
      K / 8 * s ^ 3 := by
  have h1 := bddSmooth_lapB hf
  have h := hf.abs_heat_sub_sub_sub_le (K := K)
    (by rw [lapB_eq_lap hf, lapB_eq_lap h1, lapB_eq_lap (bddSmooth_lapB h1)]; exact hK) hs x
  rwa [lapB_eq_lap hf, lapB_eq_lap h1] at h

private lemma abs_heat_sub_heat_variance_le_B {f : Space n → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |lapB (sb n) f z| ≤ K) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (z : Space n) :
    |heat a f z - heat c f z| ≤ K / 2 * |a - c| :=
  hf.abs_heat_sub_heat_variance_le (by rw [lapB_eq_lap hf]; exact hK) ha hc z

private lemma hasDerivAt_heat_mehler_B {f : Space n → ℝ} (hf : BddSmooth f) {δ : ℝ} (hδ : 0 < δ)
    (y v : Space n) {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ < 1) :
    HasDerivAt (fun θ => heat (δ * (1 - θ ^ 2)) f (y + θ • v))
      (heat (δ * (1 - θ₀ ^ 2)) (fun z => fderiv ℝ f z v) (y + θ₀ • v) -
        δ * θ₀ * heat (δ * (1 - θ₀ ^ 2)) (lapB (sb n) f) (y + θ₀ • v)) θ₀ := by
  have h := hf.hasDerivAt_heat_mehler hδ y v h0 h1
  rwa [lapB_eq_lap hf] at h

private lemma abs_heat_sub_heat_sub_le_B {f : Space n → ℝ} (hf : BddSmooth f) {K : ℝ}
    (hK : ∀ z, |lapB (sb n) (lapB (sb n) f) z| ≤ K) {a c : ℝ} (hc : 0 ≤ c) (hca : c ≤ a)
    (z : Space n) :
    |heat a f z - heat c f z - (a - c) / 2 * lapB (sb n) f z| ≤ K / 4 * a * (a - c) := by
  have h := hf.abs_heat_sub_heat_sub_le (K := K)
    (by rw [lapB_eq_lap hf, lapB_eq_lap (bddSmooth_lapB hf)]; exact hK) hc hca z
  rwa [lapB_eq_lap hf] at h

private lemma lapB_eq_sum {w : Space n → ℝ} (hw : ContDiff ℝ 2 w) (x : Space n) :
    lapB (sb n) w x = ∑ i, fderiv ℝ (fderiv ℝ w) x (sb n i) (sb n i) := by
  unfold lapB
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfd : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := (ContinuousLinearMap.apply ℝ ℝ (sb n i)).hasFDerivAt.comp x (hfd x).hasFDerivAt
  rw [show (fun z => fderiv ℝ w z (sb n i)) =
    (ContinuousLinearMap.apply ℝ ℝ (sb n i)) ∘ fderiv ℝ w from rfl, h.fderiv]
  rfl

/-- Trace of `h ↦ φ(h) v` is `φ v`. -/
private lemma trace_smulRight (φ : Space n →L[ℝ] ℝ) (v : Space n) :
    (φ.smulRight v : Space n →L[ℝ] Space n).toLinearMap.trace ℝ (Space n) = φ v := by
  rw [LinearMap.trace_eq_sum_inner _ (sb n)]
  have hx := congrArg φ ((sb n).sum_repr' v)
  rw [← hx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [inner_smul_right, mul_comm]

private lemma trace_id_space :
    LinearMap.trace ℝ (Space n) (ContinuousLinearMap.id ℝ (Space n) : Space n →ₗ[ℝ] Space n) =
      n := by
  simp

/-- The gradient in coordinates. -/
private lemma gradient_eq_sum (w : Space n → ℝ) (z : Space n) :
    gradient w z = ∑ i, fderiv ℝ w z (sb n i) • sb n i := by
  conv_lhs => rw [← (sb n).sum_repr' (gradient w z)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

private lemma hasFDerivAt_gradient {w : Space n → ℝ} (hw : ContDiff ℝ 2 w) (x : Space n) :
    HasFDerivAt (gradient w)
      (∑ i, (fderiv ℝ (fun z => fderiv ℝ w z (sb n i)) x).smulRight (sb n i)) x := by
  have hfd : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg : ∀ i, Differentiable ℝ (fun z => fderiv ℝ w z (sb n i)) := fun i z =>
    ((ContinuousLinearMap.apply ℝ ℝ (sb n i)).hasFDerivAt.comp z
        (hfd z).hasFDerivAt).differentiableAt
  rw [show gradient w = fun z => ∑ i, fderiv ℝ w z (sb n i) • sb n i from
    funext (gradient_eq_sum w)]
  exact HasFDerivAt.fun_sum fun i _ => ((hg i) x).hasFDerivAt.smul_const (sb n i)

private lemma trace_fderiv_gradient (w : Space n → ℝ) (x : Space n) :
    (∑ i, (fderiv ℝ (fun z => fderiv ℝ w z (sb n i)) x).smulRight (sb n i) :
      Space n →L[ℝ] Space n).toLinearMap.trace ℝ (Space n) = lapB (sb n) w x := by
  simp only [ContinuousLinearMap.toLinearMap_sum, map_sum, trace_smulRight]
  rfl

/-- **The tether operator in coordinates**: `n u + Du(x)(x - y) + δ Δu`. -/
private lemma tetherOperator_eq {δ : ℝ} {u : Space n → Space n → ℝ → ℝ} {y : Space n} {t : ℝ}
    (hw : ContDiff ℝ 2 fun z => u z y t) (x : Space n) :
    tetherOperator δ u x y t = n * u x y t + fderiv ℝ (fun z => u z y t) x (x - y) +
      δ * lapB (sb n) (fun z => u z y t) x := by
  set w : Space n → ℝ := fun z => u z y t with hwdef
  have hd : Differentiable ℝ w := hw.differentiable (by norm_num)
  have h1 : HasFDerivAt (fun z => w z • (z - y))
      (w x • ContinuousLinearMap.id ℝ (Space n) + (fderiv ℝ w x).smulRight (x - y)) x :=
    (hd x).hasFDerivAt.smul ((hasFDerivAt_id x).sub_const y)
  have h2 := (hasFDerivAt_gradient hw x).const_smul δ
  have h3 : HasFDerivAt (fun z => u z y t • (z - y) + δ • gradient (fun w => u w y t) z)
      ((w x • ContinuousLinearMap.id ℝ (Space n) + (fderiv ℝ w x).smulRight (x - y)) +
        δ • ∑ i, (fderiv ℝ (fun z => fderiv ℝ w z (sb n i)) x).smulRight (sb n i)) x :=
    h1.add h2
  unfold tetherOperator
  rw [h3.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, trace_smulRight, smul_eq_mul]
  rw [trace_fderiv_gradient]
  simp only [hwdef, trace_id_space]
  ring

/-- **The transport operator in coordinates.** -/
private lemma transportOperator_eq {η : ℝ} {r : Space n → ℝ → ℝ} {u : Space n → Space n → ℝ → ℝ}
    {x y : Space n} {t : ℝ} (hw : DifferentiableAt ℝ (fun z => u z y t) x)
    (hr : ContDiff ℝ 2 fun z => r z t) :
    transportOperator η r u x y t = deriv (fun s => u x y s) t +
      fderiv ℝ (fun z => u z y t) x (obstacleVelocity η r x t) -
      η⁻¹ * u x y t * lapB (sb n) (fun z => r z t) x := by
  have hv : HasFDerivAt (fun z => obstacleVelocity η r z t)
      ((-η⁻¹) • (∑ i, (fderiv ℝ (fun z => fderiv ℝ (fun z => r z t) z (sb n i)) x).smulRight
        (sb n i))) x :=
    (hasFDerivAt_gradient hr x).const_smul (-η⁻¹)
  have h1 : HasFDerivAt (fun z => u z y t • obstacleVelocity η r z t) _ x :=
    hw.hasFDerivAt.smul hv
  unfold transportOperator
  rw [h1.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, trace_smulRight, smul_eq_mul]
  rw [trace_fderiv_gradient]
  ring

/-! ### Calculus of the shifted Maxwellian -/

section Shift

variable {δ : ℝ} (hδ : 0 < δ) (y : Space n)

/-- The Maxwellian centred at the anchor `y`. -/
private noncomputable def mx (δ : ℝ) (y : Space n) (z : Space n) : ℝ := maxwellian n δ (z - y)

include hδ in
private lemma mx_eq (z : Space n) :
    mx δ y z = (2 * π * δ) ^ (-(n : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (2 * δ)) :=
  maxwellian_eq hδ _

include hδ in
private lemma mx_pos (z : Space n) : 0 < mx δ y z := by rw [mx_eq hδ]; positivity

include hδ in
private lemma contDiff_mx : ContDiff ℝ ∞ (mx δ y) := by
  have : mx δ y = fun z => (2 * π * δ) ^ (-(n : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (2 * δ)) :=
    funext (mx_eq hδ y)
  rw [this]
  have h1 : ContDiff ℝ ∞ fun z : Space n => ‖z - y‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact contDiff_const.mul ((h1.neg.div_const _).exp)

include hδ in
private lemma hasFDerivAt_mx (z : Space n) :
    HasFDerivAt (mx δ y) (-(mx δ y z / δ) • innerSL ℝ (z - y)) z := by
  have : mx δ y = fun z => (2 * π * δ) ^ (-(n : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (2 * δ)) :=
    funext (mx_eq hδ y)
  have h1 : HasFDerivAt (fun z : Space n => -‖z - y‖ ^ 2 / (2 * δ))
      (-(1 / δ) • innerSL ℝ (z - y)) z := by
    have h0 := ((hasStrictFDerivAt_norm_sq (z - y)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const y)).const_mul (-1 / (2 * δ))
    convert h0 using 1
    · ext w; simp only [Function.comp_apply, id]; ring
    · ext v; simp [two_smul]; field_simp; ring
  have h2 := (h1.exp).const_mul ((2 * π * δ) ^ (-(n : ℝ) / 2))
  rw [this]
  convert h2 using 1
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

include hδ in
private lemma fderiv_mx_apply (z v : Space n) :
    fderiv ℝ (mx δ y) z v = -(mx δ y z / δ) * ⟪z - y, v⟫ := by
  rw [(hasFDerivAt_mx hδ y z).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

include hδ in
private lemma hasFDerivAt_fderiv_mx_apply (v z : Space n) :
    HasFDerivAt (fun z => fderiv ℝ (mx δ y) z v)
      ((mx δ y z / δ ^ 2 * ⟪z - y, v⟫) • innerSL ℝ (z - y) - (mx δ y z / δ) • innerSL ℝ v) z := by
  have e : (fun z => fderiv ℝ (mx δ y) z v) = fun z => -(mx δ y z / δ) * ⟪z - y, v⟫ :=
    funext fun z => fderiv_mx_apply hδ y z v
  rw [e]
  have h1 : HasFDerivAt (fun z => -(mx δ y z / δ))
      (-(1 / δ) • (-(mx δ y z / δ) • innerSL ℝ (z - y))) z := by
    have := (hasFDerivAt_mx hδ y z).const_mul (-1 / δ)
    convert this using 1
    · ext w; ring
    · ext w; simp only [smul_apply, smul_eq_mul]; ring
  have h2 : HasFDerivAt (fun z : Space n => ⟪z - y, v⟫) (innerSL ℝ v) z := by
    have := ((innerSL ℝ v).hasFDerivAt (x := z - y)).comp z ((hasFDerivAt_id z).sub_const y)
    convert this using 1
    · ext w; simp [real_inner_comm]
    · exact (ContinuousLinearMap.comp_id _).symm
  convert h1.mul h2 using 1
  ext w
  simp only [add_apply, sub_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply]
  field_simp
  ring

include hδ in
/-- The Laplacian of the shifted Maxwellian. -/
private lemma lapB_mx (x : Space n) :
    lapB (sb n) (mx δ y) x = mx δ y x * (‖x - y‖ ^ 2 / δ ^ 2 - n / δ) := by
  unfold lapB
  simp_rw [(hasFDerivAt_fderiv_mx_apply hδ y _ x).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, Finset.sum_sub_distrib]
  have h1 : ∑ i, mx δ y x / δ ^ 2 * ⟪x - y, sb n i⟫ * ⟪x - y, sb n i⟫ =
      mx δ y x / δ ^ 2 * ‖x - y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← (sb n).sum_inner_mul_inner (x - y) (x - y),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (sb n i) (x - y)]; ring
  have h2 : ∑ i, mx δ y x / δ * ⟪sb n i, sb n i⟫ = mx δ y x / δ * n := by
    simp
    ring
  rw [h1, h2]
  field_simp

end Shift

/-! ### Product rules -/

private lemma fderiv_mul_apply' {f g : Space n → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g)
    (z v : Space n) :
    fderiv ℝ (fun z => f z * g z) z v = f z * fderiv ℝ g z v + g z * fderiv ℝ f z v := by
  rw [fderiv_fun_mul (hf z) (hg z)]
  simp only [add_apply, smul_apply, smul_eq_mul]

private lemma differentiable_dir {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) (v : Space n) :
    Differentiable ℝ fun z => fderiv ℝ f z v := by
  have hfd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact fun z => ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z
    (hfd z).hasFDerivAt).differentiableAt

/-- **Laplacian of a product.** -/
private lemma lapB_mul {f g : Space n → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : Space n) :
    lapB (sb n) (fun z => f z * g z) x = f x * lapB (sb n) g x + g x * lapB (sb n) f x +
      2 * ∑ i, fderiv ℝ f x (sb n i) * fderiv ℝ g x (sb n i) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  unfold lapB
  have e : ∀ i, (fun z => fderiv ℝ (fun z => f z * g z) z (sb n i)) =
      fun z => f z * fderiv ℝ g z (sb n i) + g z * fderiv ℝ f z (sb n i) := fun i =>
    funext fun z => fderiv_mul_apply' hfd hgd z (sb n i)
  simp_rw [e]
  have hterm : ∀ i, fderiv ℝ (fun z => f z * fderiv ℝ g z (sb n i) + g z * fderiv ℝ f z (sb n i))
      x (sb n i) = f x * fderiv ℝ (fun z => fderiv ℝ g z (sb n i)) x (sb n i) +
        g x * fderiv ℝ (fun z => fderiv ℝ f z (sb n i)) x (sb n i) +
        2 * (fderiv ℝ f x (sb n i) * fderiv ℝ g x (sb n i)) := by
    intro i
    have h1 : HasFDerivAt
        (fun z => f z * fderiv ℝ g z (sb n i) + g z * fderiv ℝ f z (sb n i)) _ x :=
      ((hfd x).hasFDerivAt.mul (differentiable_dir hg (sb n i) x).hasFDerivAt).add
        ((hgd x).hasFDerivAt.mul (differentiable_dir hf (sb n i) x).hasFDerivAt)
    rw [h1.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **The tether operator on Maxwellian-weighted functions**: `A(M g) = M (δ Δg - Dg (x - y))`. -/
private lemma ouOp_mx_mul {δ : ℝ} (hδ : 0 < δ) (y : Space n) {g : Space n → ℝ} (hg : ContDiff ℝ 2 g)
    (x : Space n) :
    n * (mx δ y x * g x) + fderiv ℝ (fun z => mx δ y z * g z) x (x - y) +
      δ * lapB (sb n) (fun z => mx δ y z * g z) x =
    mx δ y x * (δ * lapB (sb n) g x - fderiv ℝ g x (x - y)) := by
  have hm : ContDiff ℝ 2 (mx δ y) := contDiff_infty.1 (contDiff_mx hδ y) 2
  rw [fderiv_mul_apply' (hm.differentiable (by norm_num)) (hg.differentiable (by norm_num)),
    lapB_mul hm hg, lapB_mx hδ, fderiv_mx_apply hδ]
  have hsum : ∑ i, fderiv ℝ (mx δ y) x (sb n i) * fderiv ℝ g x (sb n i) =
      -(mx δ y x / δ) * fderiv ℝ g x (x - y) := by
    simp_rw [fderiv_mx_apply hδ]
    have hx := congrArg (fderiv ℝ g x) ((sb n).sum_repr' (x - y))
    rw [← hx, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, real_inner_comm]; ring
  rw [hsum, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-! ### Decay estimates -/

private lemma one_add_sq_pow_mul_exp_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (r : ℝ) :
    (1 + r ^ 2) ^ k * Real.exp (-r ^ 2 / (2 * δ)) ≤
      k.factorial * (2 * δ) ^ k * Real.exp (1 / (2 * δ)) := by
  set u := (1 + r ^ 2) / (2 * δ) with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 := Real.pow_div_factorial_le_exp u hu0 k
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h2 : (1 + r ^ 2) ^ k = (2 * δ) ^ k * u ^ k := by
    rw [hu, div_pow, mul_div_cancel₀ _ (by positivity)]
  have h3 : Real.exp u * Real.exp (-r ^ 2 / (2 * δ)) = Real.exp (1 / (2 * δ)) := by
    rw [← Real.exp_add]; congr 1; rw [hu]; field_simp; ring
  rw [h2]
  calc (2 * δ) ^ k * u ^ k * Real.exp (-r ^ 2 / (2 * δ))
      ≤ (2 * δ) ^ k * (k.factorial * Real.exp u) * Real.exp (-r ^ 2 / (2 * δ)) := by
        gcongr
        rw [div_le_iff₀ hfac] at h1; linarith
    _ = k.factorial * (2 * δ) ^ k * Real.exp (1 / (2 * δ)) := by rw [← h3]; ring

/-- Gaussians absorb polynomial weights. -/
private lemma one_add_pow_mul_exp_le {δ : ℝ} (hδ : 0 < δ) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-r ^ 2 / (2 * δ)) ≤
      2 ^ m * (m.factorial * (2 * δ) ^ m * Real.exp (1 / (2 * δ))) := by
  have h1 : (1 + r) ^ m ≤ 2 ^ m * (1 + r ^ 2) ^ m := by
    rw [← mul_pow]
    calc (1 + r) ^ m ≤ ((1 + r) ^ 2) ^ m := by
          apply pow_le_pow_left₀ (by positivity); nlinarith
      _ ≤ (2 * (1 + r ^ 2)) ^ m := by gcongr; nlinarith [sq_nonneg (r - 1)]
  calc (1 + r) ^ m * Real.exp (-r ^ 2 / (2 * δ))
      ≤ 2 ^ m * (1 + r ^ 2) ^ m * Real.exp (-r ^ 2 / (2 * δ)) := by gcongr
    _ = 2 ^ m * ((1 + r ^ 2) ^ m * Real.exp (-r ^ 2 / (2 * δ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_sq_pow_mul_exp_le hδ m r) (by positivity)

private lemma one_add_norm_le_mul (x y : Space n) : 1 + ‖x‖ ≤ (1 + ‖y‖) * (1 + ‖x - y‖) := by
  have : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    calc ‖x‖ = ‖y + (x - y)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  nlinarith [norm_nonneg y, norm_nonneg (x - y)]

/-- Schwartz functions have the decay needed for uniqueness. -/
private lemma schwartz_decay (φ : SchwartzMap (Space n) ℝ) : ∃ C, ∀ x, (1 + ‖x‖) ^ (n + 2) *
    (‖φ x‖ + ‖fderiv ℝ φ x‖ + ‖fderiv ℝ (fderiv ℝ φ) x‖) ≤ C := by
  set S := (Finset.Iic ((n + 2, 2) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ with hS
  refine ⟨3 * (2 ^ (n + 2) * S), fun x => ?_⟩
  have h0 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 2, 2)) (k := n + 2)
    (n := 0) le_rfl (by norm_num) φ x
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 2, 2)) (k := n + 2)
    (n := 1) le_rfl (by norm_num) φ x
  have h2 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n + 2, 2)) (k := n + 2)
    (n := 2) le_rfl (by norm_num) φ x
  rw [norm_iteratedFDeriv_zero] at h0
  rw [norm_iteratedFDeriv_one] at h1
  have e2 : ‖iteratedFDeriv ℝ 2 φ x‖ = ‖fderiv ℝ (fderiv ℝ φ) x‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  rw [e2] at h2
  rw [mul_add, mul_add]
  linarith

/-- The real inner product as a continuous bilinear map. -/
private noncomputable def innerR (n : ℕ) : Space n →L[ℝ] Space n →L[ℝ] ℝ := innerSL ℝ

private lemma innerR_apply (v w : Space n) : innerR n v w = ⟪v, w⟫ := rfl

private lemma norm_innerSL_le' : ‖innerR n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [show innerR n v = innerSL ℝ v from rfl, innerSL_apply_norm, one_mul]

private lemma hasFDerivAt_innerSL_sub (y x : Space n) :
    HasFDerivAt (fun z : Space n => innerSL ℝ (z - y)) (innerR n) x := by
  have := (innerR n).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  rw [ContinuousLinearMap.comp_id] at this
  exact this

set_option synthInstance.maxHeartbeats 200000 in -- instances on `E →L[ℝ] E →L[ℝ] ℝ`
/-- Pointwise bounds for the first two derivatives of `M g`. -/
private lemma norm_mx_mul_le {δ : ℝ} (hδ : 0 < δ) (y : Space n) {g : Space n → ℝ}
    (hg : ContDiff ℝ 2 g) {K : ℝ} (h0 : ∀ z, ‖g z‖ ≤ K * (1 + ‖z - y‖))
    (h1 : ∀ z, ‖fderiv ℝ g z‖ ≤ K) (h2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ K) (x : Space n) :
    ‖mx δ y x * g x‖ + ‖fderiv ℝ (fun z => mx δ y z * g z) x‖ +
      ‖fderiv ℝ (fderiv ℝ (fun z => mx δ y z * g z)) x‖ ≤
      12 * K * (1 + 1 / δ) ^ 2 * mx δ y x * (1 + ‖x - y‖) ^ 3 := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h1 0)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hgfd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hmd : ∀ z, HasFDerivAt (mx δ y) (-(mx δ y z / δ) • innerSL ℝ (z - y)) z :=
    hasFDerivAt_mx hδ y
  -- first derivative of `M g`
  have hD : ∀ z, HasFDerivAt (fun z => mx δ y z * g z)
      (mx δ y z • fderiv ℝ g z + g z • (-(mx δ y z / δ) • innerSL ℝ (z - y))) z :=
    fun z => (hmd z).mul (hgd z).hasFDerivAt
  have hDf : fderiv ℝ (fun z => mx δ y z * g z) =
      fun z => mx δ y z • fderiv ℝ g z + ((-(1 / δ)) * (g z * mx δ y z)) • innerSL ℝ (z - y) := by
    ext z : 1
    rw [(hD z).fderiv]
    congr 1
    rw [smul_smul]; congr 1; ring
  -- second derivative
  have hs : HasFDerivAt (fun z => (-(1 / δ)) * (g z * mx δ y z))
      ((-(1 / δ)) • (g x • (-(mx δ y x / δ) • innerSL ℝ (x - y)) + mx δ y x • fderiv ℝ g x)) x :=
    ((hgd x).hasFDerivAt.mul (hmd x)).const_mul (-(1 / δ))
  have hD2 := ((hmd x).smul (hgfd x).hasFDerivAt).add (hs.smul (hasFDerivAt_innerSL_sub y x))
  have hD2f : fderiv ℝ (fderiv ℝ (fun z => mx δ y z * g z)) x =
      (mx δ y x • fderiv ℝ (fderiv ℝ g) x +
        (-(mx δ y x / δ) • innerSL ℝ (x - y)).smulRight (fderiv ℝ g x)) +
      (((-(1 / δ)) * (g x * mx δ y x)) • innerR n +
        ((-(1 / δ)) • (g x • (-(mx δ y x / δ) • innerSL ℝ (x - y)) +
          mx δ y x • fderiv ℝ g x)).smulRight (innerSL ℝ (x - y))) := by
    rw [hDf]; exact hD2.fderiv
  -- abbreviations
  set m := mx δ y x with hm
  set r := ‖x - y‖ with hr
  have hm0 : 0 < m := mx_pos hδ y x
  have hr0 : 0 ≤ r := norm_nonneg _
  have ha : 0 < 1 / δ := by positivity
  have hinner : ‖innerSL ℝ (x - y)‖ = r := innerSL_apply_norm ℝ (x - y)
  have hg0 := h0 x
  have hg1 := h1 x
  have hg2 := h2 x
  rw [← hr] at hg0
  -- the three norms
  have n0 : ‖m * g x‖ ≤ m * (K * (1 + r)) := by
    rw [norm_mul, Real.norm_of_nonneg hm0.le]; gcongr
  have n1 : ‖fderiv ℝ (fun z => mx δ y z * g z) x‖ ≤ m * K + K * (1 + r) * (m / δ) * r := by
    rw [hDf]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hinner, Real.norm_of_nonneg hm0.le, norm_mul, norm_neg, norm_mul,
      Real.norm_of_nonneg hm0.le, Real.norm_of_nonneg ha.le]
    have : 1 / δ * (‖g x‖ * m) * r ≤ K * (1 + r) * (m / δ) * r := by
      calc 1 / δ * (‖g x‖ * m) * r = ‖g x‖ * (m / δ) * r := by ring
        _ ≤ _ := by gcongr
    have : m * ‖fderiv ℝ g x‖ ≤ m * K := by gcongr
    linarith
  have hvn : ‖(-(m / δ)) • innerSL ℝ (x - y)‖ ≤ m / δ * r := by
    refine ((innerSL ℝ (x - y)).opNorm_smul_le (-(m / δ))).trans ?_
    rw [norm_neg, Real.norm_of_nonneg (by positivity), hinner]
  have n2 : ‖fderiv ℝ (fderiv ℝ (fun z => mx δ y z * g z)) x‖ ≤
      m * K + m / δ * r * K + (K * (1 + r) * (m / δ) +
        (1 / δ) * (K * (1 + r) * (m / δ) * r + m * K) * r) := by
    rw [hD2f]
    have b1 : ‖m • fderiv ℝ (fderiv ℝ g) x‖ ≤ m * K :=
      ((fderiv ℝ (fderiv ℝ g) x).opNorm_smul_le m).trans
        (by rw [Real.norm_of_nonneg hm0.le]; gcongr)
    have b2 : ‖((-(m / δ)) • innerSL ℝ (x - y)).smulRight (fderiv ℝ g x)‖ ≤ m / δ * r * K := by
      refine (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans ?_
      exact mul_le_mul hvn hg1 (norm_nonneg _) (by positivity)
    have b3 : ‖((-(1 / δ)) * (g x * m)) • innerR n‖ ≤ K * (1 + r) * (m / δ) := by
      refine ((innerR n).opNorm_smul_le ((-(1 / δ)) * (g x * m))).trans ?_
      have h3 : ‖(-(1 / δ)) * (g x * m)‖ ≤ K * (1 + r) * (m / δ) := by
        rw [norm_mul, norm_neg, norm_mul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hm0.le]
        calc 1 / δ * (‖g x‖ * m) = ‖g x‖ * (m / δ) := by ring
          _ ≤ _ := by gcongr
      calc _ ≤ K * (1 + r) * (m / δ) * 1 :=
            mul_le_mul h3 norm_innerSL_le' (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
        _ = _ := mul_one _
    have b4 : ‖((-(1 / δ)) • (g x • ((-(m / δ)) • innerSL ℝ (x - y)) +
        m • fderiv ℝ g x)).smulRight (innerSL ℝ (x - y))‖ ≤
        1 / δ * (K * (1 + r) * (m / δ) * r + m * K) * r := by
      refine (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans ?_
      rw [hinner]
      gcongr
      refine ((g x • ((-(m / δ)) • innerSL ℝ (x - y)) +
        m • fderiv ℝ g x).opNorm_smul_le (-(1 / δ))).trans ?_
      rw [norm_neg, Real.norm_of_nonneg ha.le]
      gcongr
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (((-(m / δ)) • innerSL ℝ (x - y)).opNorm_smul_le (g x)).trans ?_
        calc ‖g x‖ * ‖(-(m / δ)) • innerSL ℝ (x - y)‖ ≤ K * (1 + r) * (m / δ * r) :=
              mul_le_mul hg0 hvn (norm_nonneg _) (by positivity)
          _ = K * (1 + r) * (m / δ) * r := by ring
      · refine ((fderiv ℝ g x).opNorm_smul_le m).trans ?_
        rw [Real.norm_of_nonneg hm0.le]; gcongr
    calc _ ≤ _ := norm_add_le (E := Space n →L[ℝ] Space n →L[ℝ] ℝ) _ _
      _ ≤ (m * K + m / δ * r * K) + (K * (1 + r) * (m / δ) +
            1 / δ * (K * (1 + r) * (m / δ) * r + m * K) * r) :=
          add_le_add ((norm_add_le (E := Space n →L[ℝ] Space n →L[ℝ] ℝ) _ _).trans
            (add_le_add b1 b2))
            ((norm_add_le (E := Space n →L[ℝ] Space n →L[ℝ] ℝ) _ _).trans (add_le_add b3 b4))
      _ = _ := by ring
  -- combine
  have hq : 1 ≤ 1 + r := by linarith
  have hb1 : (1 : ℝ) ≤ 1 + 1 / δ := by linarith
  have hb2 : 1 / δ ≤ 1 + 1 / δ := by linarith
  set q := 1 + r with hq'
  set A := 1 + 1 / δ with hA
  have hr' : r ≤ q := by linarith
  have hmK : 0 ≤ m * K := by positivity
  have key : ∀ (a b : ℕ), a ≤ 3 → b ≤ 2 → m * K * r ^ a * (1 / δ) ^ b ≤ m * K * q ^ 3 * A ^ 2 := by
    intro a b ha3 hb2'
    have h1' : r ^ a ≤ q ^ 3 := (pow_le_pow_left₀ hr0 hr' a).trans (pow_le_pow_right₀ hq ha3)
    have h2' : (1 / δ) ^ b ≤ A ^ 2 :=
      (pow_le_pow_left₀ ha.le hb2 b).trans (pow_le_pow_right₀ hb1 hb2')
    gcongr
  have k00 := key 0 0 (by norm_num) (by norm_num)
  have k10 := key 1 0 (by norm_num) (by norm_num)
  have k11 := key 1 1 (by norm_num) (by norm_num)
  have k21 := key 2 1 (by norm_num) (by norm_num)
  have k01 := key 0 1 (by norm_num) (by norm_num)
  have k22 := key 2 2 (by norm_num) (by norm_num)
  have k32 := key 3 2 (by norm_num) (by norm_num)
  simp only [pow_zero, pow_one, mul_one] at k00 k10 k11 k21 k01 k22 k32
  have e : m * (K * q) + (m * K + K * q * (m / δ) * r) +
      (m * K + m / δ * r * K + (K * q * (m / δ) + 1 / δ * (K * q * (m / δ) * r + m * K) * r)) =
      m * K + m * K * r + m * K + m * K * r * (1 / δ) + m * K * r ^ 2 * (1 / δ) +
        m * K + m * K * r * (1 / δ) + m * K * (1 / δ) + m * K * r * (1 / δ) +
        m * K * r ^ 2 * (1 / δ) ^ 2 + m * K * r ^ 3 * (1 / δ) ^ 2 + m * K * r * (1 / δ) := by
    rw [hq']; field_simp; ring
  have total : m * (K * q) + (m * K + K * q * (m / δ) * r) +
      (m * K + m / δ * r * K + (K * q * (m / δ) + 1 / δ * (K * q * (m / δ) * r + m * K) * r)) ≤
      12 * (m * K * q ^ 3 * A ^ 2) := by
    rw [e]; linarith
  calc _ ≤ m * (K * q) + (m * K + K * q * (m / δ) * r) +
        (m * K + m / δ * r * K + (K * q * (m / δ) + 1 / δ * (K * q * (m / δ) * r + m * K) * r)) :=
        add_le_add (add_le_add n0 n1) n2
    _ ≤ 12 * (m * K * q ^ 3 * A ^ 2) := total
    _ = 12 * K * (1 + 1 / δ) ^ 2 * m * (1 + r) ^ 3 := by rw [hq', hA]; ring

/-- Decay of Maxwellian-weighted functions. -/
private lemma decay_mx_mul {δ : ℝ} (hδ : 0 < δ) (y : Space n) {g : Space n → ℝ}
    (hg : ContDiff ℝ 2 g) {K : ℝ} (h0 : ∀ z, ‖g z‖ ≤ K * (1 + ‖z - y‖))
    (h1 : ∀ z, ‖fderiv ℝ g z‖ ≤ K) (h2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ K) :
    ∃ C, ∀ x, (1 + ‖x‖) ^ (n + 2) * (‖mx δ y x * g x‖ +
      ‖fderiv ℝ (fun z => mx δ y z * g z) x‖ +
      ‖fderiv ℝ (fderiv ℝ (fun z => mx δ y z * g z)) x‖) ≤ C := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h1 0)
  set c : ℝ := (2 * π * δ) ^ (-(n : ℝ) / 2) with hc
  set L : ℝ := 2 ^ (n + 5) * ((n + 5).factorial * (2 * δ) ^ (n + 5) * Real.exp (1 / (2 * δ)))
  refine ⟨12 * K * (1 + 1 / δ) ^ 2 * c * (1 + ‖y‖) ^ (n + 2) * L, fun x => ?_⟩
  have hb := norm_mx_mul_le hδ y hg h0 h1 h2 x
  have hpoly : (1 + ‖x‖) ^ (n + 2) ≤ (1 + ‖y‖) ^ (n + 2) * (1 + ‖x - y‖) ^ (n + 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (one_add_norm_le_mul x y) _
  have hexp := one_add_pow_mul_exp_le hδ (n + 5) (norm_nonneg (x - y))
  have hmx : mx δ y x = c * Real.exp (-‖x - y‖ ^ 2 / (2 * δ)) := mx_eq hδ y x
  have hS : 0 ≤ ‖mx δ y x * g x‖ + ‖fderiv ℝ (fun z => mx δ y z * g z) x‖ +
      ‖fderiv ℝ (fderiv ℝ (fun z => mx δ y z * g z)) x‖ := by positivity
  calc (1 + ‖x‖) ^ (n + 2) * _
      ≤ ((1 + ‖y‖) ^ (n + 2) * (1 + ‖x - y‖) ^ (n + 2)) *
          (12 * K * (1 + 1 / δ) ^ 2 * mx δ y x * (1 + ‖x - y‖) ^ 3) :=
        mul_le_mul hpoly hb hS (by positivity)
    _ = 12 * K * (1 + 1 / δ) ^ 2 * c * (1 + ‖y‖) ^ (n + 2) *
          ((1 + ‖x - y‖) ^ (n + 5) * Real.exp (-‖x - y‖ ^ 2 / (2 * δ))) := by
        rw [hmx]; ring
    _ ≤ _ := by gcongr

private lemma integral_mx {δ : ℝ} (hδ : 0 < δ) (y : Space n) : ∫ z, mx δ y z = 1 := by
  unfold mx
  rw [integral_sub_right_eq_self (fun z => maxwellian n δ z) y, maxwellian_eq_heatKernel hδ]
  exact integral_heatKernel (by positivity)

private lemma integrable_mx {δ : ℝ} (hδ : 0 < δ) (y : Space n) : Integrable (mx δ y) := by
  unfold mx
  rw [maxwellian_eq_heatKernel hδ]
  exact (integrable_heatKernel (by positivity)).comp_sub_right y

/-! ### Uniqueness for the coefficient equations -/

private lemma lapB_sub {a b : Space n → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (x : Space n) :
    lapB (sb n) (fun z => a z - b z) x = lapB (sb n) a x - lapB (sb n) b x := by
  unfold lapB
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have had := ha.differentiable (by norm_num)
  have hbd := hb.differentiable (by norm_num)
  have e : (fun z => fderiv ℝ (fun z => a z - b z) z (sb n i)) =
      fun z => fderiv ℝ a z (sb n i) - fderiv ℝ b z (sb n i) := by
    ext z; rw [fderiv_fun_sub (had z) (hbd z)]; rfl
  rw [e, fderiv_fun_sub (differentiable_dir ha _ x) (differentiable_dir hb _ x)]
  rfl

/-- Two decaying solutions of the same tether equation with the same mass coincide. -/
private lemma eq_of_ou {δ : ℝ} (y : Space n) {a b : Space n → ℝ} (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) {Ca Cb : ℝ}
    (hda : ∀ x, (1 + ‖x‖) ^ (n + 2) * (‖a x‖ + ‖fderiv ℝ a x‖ + ‖fderiv ℝ (fderiv ℝ a) x‖) ≤ Ca)
    (hdb : ∀ x, (1 + ‖x‖) ^ (n + 2) * (‖b x‖ + ‖fderiv ℝ b x‖ + ‖fderiv ℝ (fderiv ℝ b) x‖) ≤ Cb)
    (heq : ∀ x, n * a x + fderiv ℝ a x (x - y) + δ * lapB (sb n) a x =
      n * b x + fderiv ℝ b x (x - y) + δ * lapB (sb n) b x)
    (hint : ∫ x, a x = ∫ x, b x) : a = b := by
  have had := ha.differentiable (by norm_num)
  have hbd := hb.differentiable (by norm_num)
  have hafd : Differentiable ℝ (fderiv ℝ a) :=
    (ha.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hbfd : Differentiable ℝ (fderiv ℝ b) :=
    (hb.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun z => a z - b z) = fun z => fderiv ℝ a z - fderiv ℝ b z := by
    ext z : 1; exact fderiv_fun_sub (had z) (hbd z)
  have hD2 : ∀ x, fderiv ℝ (fderiv ℝ (fun z => a z - b z)) x =
      fderiv ℝ (fderiv ℝ a) x - fderiv ℝ (fderiv ℝ b) x := by
    intro x; rw [hD]; exact fderiv_fun_sub (hafd x) (hbfd x)
  -- integrability of `a` and `b` from decay
  have hia : Integrable a := by
    refine (integrable_of_poly_decay ha.continuous.aestronglyMeasurable (C := Ca)
      fun x => ?_).1
    rw [finrank_space]
    refine le_trans ?_ (hda x)
    gcongr
    linarith [norm_nonneg (fderiv ℝ a x), norm_nonneg (fderiv ℝ (fderiv ℝ a) x)]
  have hib : Integrable b := by
    refine (integrable_of_poly_decay hb.continuous.aestronglyMeasurable (C := Cb)
      fun x => ?_).1
    rw [finrank_space]
    refine le_trans ?_ (hdb x)
    gcongr
    linarith [norm_nonneg (fderiv ℝ b x), norm_nonneg (fderiv ℝ (fderiv ℝ b) x)]
  have hzero := eq_zero_of_ou_real (sb n) (u := fun z => a z - b z) (δ := δ) y (ha.sub hb)
    (C := Ca + Cb) (fun x => ?_) (fun x => ?_) ?_
  · ext x; have := congrFun hzero x; simp only [Pi.zero_apply, sub_eq_zero] at this; exact this
  · rw [finrank_space, hD2 x, hD]
    calc (1 + ‖x‖) ^ (n + 2) * (‖a x - b x‖ + ‖fderiv ℝ a x - fderiv ℝ b x‖ +
          ‖fderiv ℝ (fderiv ℝ a) x - fderiv ℝ (fderiv ℝ b) x‖)
        ≤ (1 + ‖x‖) ^ (n + 2) * ((‖a x‖ + ‖fderiv ℝ a x‖ + ‖fderiv ℝ (fderiv ℝ a) x‖) +
            (‖b x‖ + ‖fderiv ℝ b x‖ + ‖fderiv ℝ (fderiv ℝ b) x‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := norm_sub_le (a x) (b x)
          have := norm_sub_le (fderiv ℝ a x) (fderiv ℝ b x)
          have := norm_sub_le (fderiv ℝ (fderiv ℝ a) x) (fderiv ℝ (fderiv ℝ b) x)
          linarith
      _ ≤ Ca + Cb := by rw [mul_add]; exact add_le_add (hda x) (hdb x)
  · rw [Fintype.card_fin]
    change (n : ℝ) * (a x - b x) + fderiv ℝ (fun z => a z - b z) x (x - y) +
      δ * lapB (sb n) (fun z => a z - b z) x = 0
    rw [lapB_sub ha hb, hD]
    simp only [sub_apply]
    have := heq x
    linarith
  · rw [integral_sub hia hib, hint, sub_self]

/-! ### The leading coefficient -/

private lemma contDiff_slice {F : Space n → Space n → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ fun p : Space n × Space n × ℝ => F p.1 p.2.1 p.2.2) (y : Space n) (t : ℝ) :
    ContDiff ℝ ∞ fun z => F z y t :=
  hF.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))

private lemma lapB_const (c : ℝ) (x : Space n) : lapB (sb n) (fun _ => c) x = 0 := by
  simp [lapB]

/-- **The leading coefficient is the Maxwellian** (Theorem 2, `f₀ = M_δ(x - y)`). -/
private theorem coeff_zero_eq {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ}
    (hcoeff : IsCoefficientHierarchy η r F) {δ : ℝ} (hδ : 0 < δ) (y : Space n) (t : ℝ) :
    (fun x => F δ 0 x y t) = mx δ y := by
  obtain ⟨hsm, hsx, -, hint, hpde⟩ := hcoeff δ hδ
  have ha : ContDiff ℝ 2 fun z => F δ 0 z y t := contDiff_infty.1 (contDiff_slice (hsm 0) y t) 2
  have hb : ContDiff ℝ 2 (mx δ y) := contDiff_infty.1 (contDiff_mx hδ y) 2
  obtain ⟨φ, hφ⟩ := hsx 0 y t
  have hφ' : (fun z => F δ 0 z y t) = ⇑φ := funext fun z => (hφ z).symm
  obtain ⟨Ca, hda⟩ := schwartz_decay φ
  obtain ⟨Cb, hdb⟩ := decay_mx_mul hδ y (g := fun _ => (1 : ℝ)) contDiff_const (K := 1)
    (fun z => by rw [norm_one, one_mul]; linarith [norm_nonneg (z - y)])
    (fun z => by rw [fderiv_const_apply]; simp)
    (fun z => by
      rw [show fderiv ℝ (fun _ : Space n => (1 : ℝ)) = 0 from fderiv_const _]
      rw [show (0 : Space n → Space n →L[ℝ] ℝ) = fun _ => 0 from rfl, fderiv_const_apply,
        ContinuousLinearMap.opNorm_zero]
      norm_num)
  simp only [mul_one] at hdb
  refine eq_of_ou (δ := δ) y ha hb (Ca := Ca) (Cb := Cb)
    (fun x => by rw [hφ']; simpa only [hφ] using hda x) hdb (fun x => ?_) ?_
  · have h1 := (hpde x y t).1
    rw [tetherOperator_eq ha x] at h1
    have h2 : (n : ℝ) * mx δ y x + fderiv ℝ (mx δ y) x (x - y) +
        δ * lapB (sb n) (mx δ y) x = 0 := by
      have := ouOp_mx_mul hδ y (g := fun _ => (1 : ℝ)) contDiff_const x
      simpa [lapB_const, fderiv_const_apply] using this
    rw [h1, h2]
  · rw [hint 0 y t, integral_mx hδ]; simp

/-! ### Slices of space-time fields -/

private lemma iteratedFDeriv_slice_le {r : Space n → ℝ → ℝ}
    (hr : ContDiff ℝ ∞ fun p : Space n × ℝ => r p.1 p.2) (k : ℕ) (t : ℝ) (x : Space n) :
    ‖iteratedFDeriv ℝ k (fun z => r z t) x‖ ≤
      ‖iteratedFDeriv ℝ k (fun p : Space n × ℝ => r p.1 p.2) (x, t)‖ := by
  set R : Space n × ℝ → ℝ := fun p => r p.1 p.2
  set g : Space n × ℝ → ℝ := fun q => R (q + ((0 : Space n), t))
  have hg : ContDiff ℝ ∞ g := hr.comp (contDiff_id.add contDiff_const)
  have e : (fun z => r z t) = g ∘ (ContinuousLinearMap.inl ℝ (Space n) ℝ) := by
    ext z; simp [g, R]
  rw [e, (ContinuousLinearMap.inl ℝ (Space n) ℝ).iteratedFDeriv_comp_right hg x
    (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hinl : ‖ContinuousLinearMap.inl ℝ (Space n) ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  calc ‖iteratedFDeriv ℝ k g ((ContinuousLinearMap.inl ℝ (Space n) ℝ) x)‖ *
        ∏ _i : Fin k, ‖ContinuousLinearMap.inl ℝ (Space n) ℝ‖
      ≤ ‖iteratedFDeriv ℝ k g ((ContinuousLinearMap.inl ℝ (Space n) ℝ) x)‖ * 1 := by
        gcongr
        rw [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hinl
    _ = ‖iteratedFDeriv ℝ k R (x, t)‖ := by
        rw [mul_one, show g = fun q => R (q + ((0 : Space n), t)) from rfl,
          iteratedFDeriv_comp_add_right]
        simp

/-- A bounded smooth space-time field has bounded smooth spatial slices, uniformly in time. -/
private lemma BoundedSmooth.slice {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (t : ℝ) :
    BddSmooth fun z => r z t := by
  refine ⟨hr.1.comp (contDiff_id.prodMk contDiff_const), fun k => ?_⟩
  obtain ⟨C, hC⟩ := hr.2 k
  exact ⟨C, fun x => (iteratedFDeriv_slice_le hr.1 k t x).trans (hC _)⟩

private lemma BoundedSmooth.slice_bound {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (k : ℕ) :
    ∃ C, ∀ t x, ‖iteratedFDeriv ℝ k (fun z => r z t) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hr.2 k
  exact ⟨C, fun t x => (iteratedFDeriv_slice_le hr.1 k t x).trans (hC _)⟩

/-! ### Integrals against the Maxwellian -/

private lemma integral_mx_mul {δ : ℝ} (hδ : 0 < δ) (y : Space n) {f : Space n → ℝ}
    (hf : Continuous f) : ∫ x, mx δ y x * f x = heat δ f y := by
  have h := integral_add_right_eq_self (μ := volume) (fun x => mx δ y x * f x) y
  rw [← h]
  simp only [mx, add_sub_cancel_right, maxwellian_eq_heatKernel hδ]
  rw [integral_heatKernel_mul (by positivity) (g := fun z => f (z + y)) (by fun_prop),
    show 2 * (δ / 2) = δ by ring, heat]
  simp [add_comm]

private lemma integral_mx_mul_anchor {δ : ℝ} (hδ : 0 < δ) (x : Space n) {k : Space n → ℝ}
    (hk : Continuous k) : ∫ y, mx δ y x * k y = heat δ k x := by
  have h := integral_sub_left_eq_self (μ := volume) (fun y => mx δ y x * k y) x
  rw [← h]
  simp only [mx, sub_sub_cancel, maxwellian_eq_heatKernel hδ]
  have h2 := integral_heatKernel_mul_sub (V := Space n) (t := δ / 2) (by positivity) hk x
  rw [show 2 * (δ / 2) = δ by ring] at h2
  exact h2

/-! ### Linearity of the Laplacian -/

private lemma lapB_const_mul (c : ℝ) {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) (x : Space n) :
    lapB (sb n) (fun z => c * f z) x = c * lapB (sb n) f x := by
  unfold lapB
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := hf.differentiable (by norm_num)
  have e : (fun z => fderiv ℝ (fun z => c * f z) z (sb n i)) =
      fun z => c * fderiv ℝ f z (sb n i) := by
    ext z; rw [fderiv_const_mul (hd z)]; rfl
  rw [e, fderiv_const_mul (differentiable_dir hf _ x)]
  rfl

private lemma lapB_add {a b : Space n → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (x : Space n) :
    lapB (sb n) (fun z => a z + b z) x = lapB (sb n) a x + lapB (sb n) b x := by
  unfold lapB
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have had := ha.differentiable (by norm_num)
  have hbd := hb.differentiable (by norm_num)
  have e : (fun z => fderiv ℝ (fun z => a z + b z) z (sb n i)) =
      fun z => fderiv ℝ a z (sb n i) + fderiv ℝ b z (sb n i) := by
    ext z; rw [fderiv_fun_add (had z) (hbd z)]; rfl
  rw [e, fderiv_fun_add (differentiable_dir ha _ x) (differentiable_dir hb _ x)]
  rfl

/-- Derivative bounds of a bounded-smooth function in the form used by `decay_mx_mul`. -/
private lemma BddSmooth.decay_bounds {g : Space n → ℝ} (hg : BddSmooth g) (y : Space n) :
    ∃ K, (∀ z, ‖g z‖ ≤ K * (1 + ‖z - y‖)) ∧ (∀ z, ‖fderiv ℝ g z‖ ≤ K) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ K := by
  obtain ⟨C0, h0⟩ := hg.2 0
  obtain ⟨C1, h1⟩ := hg.2 1
  obtain ⟨C2, h2⟩ := hg.2 2
  refine ⟨|C0| + |C1| + |C2|, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have := h0 z
    rw [norm_iteratedFDeriv_zero] at this
    have hz : 0 ≤ ‖z - y‖ := norm_nonneg _
    nlinarith [abs_nonneg C0, abs_nonneg C1, abs_nonneg C2, le_abs_self C0]
  · have := h1 z
    rw [norm_iteratedFDeriv_one] at this
    linarith [abs_nonneg C0, abs_nonneg C2, le_abs_self C1]
  · have := h2 z
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
    linarith [abs_nonneg C0, abs_nonneg C1, le_abs_self C2]

private lemma inner_gradient_eq (f : Space n → ℝ) (x v : Space n) :
    ⟪v, gradient f x⟫ = fderiv ℝ f x v := by
  rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply

private lemma integrable_mx_mul {δ : ℝ} (hδ : 0 < δ) (y : Space n) {f : Space n → ℝ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) : Integrable fun z => mx δ y z * f z :=
  (integrable_mx hδ y).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hC)

/-! ### The first-order coefficient -/

/-- **The first-order coefficient** (Lemma 2): `f₁ = δ⁻¹ M_δ(x - y) (V(x) - (M_δ ⋆ V)(y))` with
`V = -r/η`. -/
private theorem coeff_one_eq {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ}
    (hr : BoundedSmooth r) (hcoeff : IsCoefficientHierarchy η r F) {δ : ℝ} (hδ : 0 < δ)
    (y : Space n) (t : ℝ) :
    (fun x => F δ 1 x y t) = fun x => mx δ y x *
      (δ⁻¹ * (-(η⁻¹) * r x t - heat δ (fun z => -(η⁻¹) * r z t) y)) := by
  obtain ⟨hsm, hsx, -, hint, hpde⟩ := hcoeff δ hδ
  set W := heat δ (fun z => -(η⁻¹) * r z t) y with hW
  set g : Space n → ℝ := fun x => δ⁻¹ * (-(η⁻¹) * r x t - W) with hg
  have hrt : BddSmooth fun z => r z t := hr.slice t
  have hgs : BddSmooth g := by
    have : g = fun x => δ⁻¹ * (-(η⁻¹) * r x t + -W) := by ext x; simp only [hg]; ring
    rw [this]; exact ((hrt.const_mul _).add (BddSmooth.const _)).const_mul _
  have hg2 : ContDiff ℝ 2 g := contDiff_infty.1 hgs.1 2
  have hr2 : ContDiff ℝ 2 (fun z => r z t) := contDiff_infty.1 hrt.1 2
  have hrd : Differentiable ℝ (fun z => r z t) := hr2.differentiable (by norm_num)
  have ha : ContDiff ℝ 2 fun z => F δ 1 z y t := contDiff_infty.1 (contDiff_slice (hsm 1) y t) 2
  have hm : ContDiff ℝ 2 (mx δ y) := contDiff_infty.1 (contDiff_mx hδ y) 2
  have hb : ContDiff ℝ 2 fun z => mx δ y z * g z := hm.mul hg2
  obtain ⟨φ, hφ⟩ := hsx 1 y t
  have hφ' : (fun z => F δ 1 z y t) = ⇑φ := funext fun z => (hφ z).symm
  obtain ⟨Ca, hda⟩ := schwartz_decay φ
  obtain ⟨K, hK0, hK1, hK2⟩ := BddSmooth.decay_bounds hgs y
  obtain ⟨Cb, hdb⟩ := decay_mx_mul hδ y hg2 hK0 hK1 hK2
  refine eq_of_ou (δ := δ) y ha hb (Ca := Ca) (Cb := Cb)
    (fun x => by rw [hφ']; simpa only [hφ] using hda x) hdb (fun x => ?_) ?_
  · -- the equation
    have h1 := (hpde x y t).2.1
    rw [tetherOperator_eq ha x] at h1
    have h0 : ∀ s, (fun x => F δ 0 x y s) = mx δ y := fun s => coeff_zero_eq hcoeff hδ y s
    have hd0 : DifferentiableAt ℝ (fun z => F δ 0 z y t) x := by
      rw [h0 t]; exact (hm.differentiable (by norm_num)) x
    rw [transportOperator_eq hd0 hr2] at h1
    have hconst : (fun s => F δ 0 x y s) = fun _ => mx δ y x := by
      ext s; exact congrFun (h0 s) x
    have hF0 : F δ 0 x y t = mx δ y x := congrFun (h0 t) x
    rw [hconst, deriv_const, h0 t, hF0] at h1
    rw [h1, ouOp_mx_mul hδ y hg2 x]
    have hgd : HasFDerivAt g ((δ⁻¹ * -(η⁻¹)) • fderiv ℝ (fun z => r z t) x) x := by
      have := (((hrd x).hasFDerivAt.const_mul (-(η⁻¹))).sub_const W).const_mul δ⁻¹
      rw [smul_smul] at this
      exact this
    have hlap : lapB (sb n) g x = δ⁻¹ * -(η⁻¹) * lapB (sb n) (fun z => r z t) x := by
      have e : g = fun z => δ⁻¹ * ((fun z => -(η⁻¹) * r z t) z + (fun _ => -W) z) := by
        ext z; simp only [hg]; ring
      rw [e, lapB_const_mul _ ((contDiff_const.mul hr2).add contDiff_const),
        lapB_add (contDiff_const.mul hr2) contDiff_const, lapB_const_mul _ hr2, lapB_const]
      ring
    have hv : fderiv ℝ (mx δ y) x (obstacleVelocity η r x t) =
        mx δ y x / δ * η⁻¹ * fderiv ℝ (fun z => r z t) x (x - y) := by
      rw [fderiv_mx_apply hδ, obstacleVelocity, inner_smul_right, inner_gradient_eq]
      ring
    rw [hgd.fderiv, hlap, hv]
    simp only [smul_apply, smul_eq_mul]
    field_simp
    ring
  · -- the masses
    have hV : Continuous fun z => -(η⁻¹) * r z t := continuous_const.mul hrt.continuous
    obtain ⟨CV, hCV⟩ := (hrt.const_mul (-(η⁻¹))).bound
    rw [hint 1 y t]
    simp only [one_ne_zero, ↓reduceIte]
    have e : (fun z => mx δ y z * g z) =
        fun z => δ⁻¹ * (mx δ y z * (-(η⁻¹) * r z t)) - δ⁻¹ * W * mx δ y z := by
      ext z; simp only [hg]; ring
    rw [e, integral_sub ((integrable_mx_mul hδ y hV hCV).const_mul _)
      ((integrable_mx hδ y).const_mul _), integral_const_mul, integral_const_mul,
      integral_mx_mul hδ y hV, integral_mx hδ, hW]
    ring

/-! ### The Mehler inverse of the tether operator -/

section Mehler

/-- Variance along the Mehler path. -/
private noncomputable def mvar (δ θ : ℝ) : ℝ := δ * (1 - θ ^ 2)

/-- Point along the Mehler path. -/
private noncomputable def mpt (y x : Space n) (θ : ℝ) : Space n := y + θ • (x - y)

/-- The Mehler integrand. -/
private noncomputable def mehlerΨ (U : Space n → ℝ) (δ : ℝ) (y : Space n) (θ : ℝ)
    (x : Space n) : ℝ :=
  (heat (mvar δ θ) U (mpt y x θ) - heat δ U y) / θ

/-- The Mehler solution of `δ ΔP - DP(x - y) = δ (U - heat δ U y)`. -/
private noncomputable def mehlerP (U : Space n → ℝ) (δ : ℝ) (y : Space n) (x : Space n) : ℝ :=
  -δ * ∫ θ in Set.Ioc (0 : ℝ) 1, mehlerΨ U δ y θ x

/-- Integrand of the first derivative. -/
private noncomputable def mehlerD (U : Space n → ℝ) (δ : ℝ) (y : Space n) (θ : ℝ) (x : Space n) :
    Space n →L[ℝ] ℝ :=
  heat (mvar δ θ) (fderiv ℝ U) (mpt y x θ)

variable {U : Space n → ℝ} {δ : ℝ} {y : Space n}

private lemma hasFDerivAt_mpt (y : Space n) (θ : ℝ) (x : Space n) :
    HasFDerivAt (fun x => mpt y x θ) (θ • ContinuousLinearMap.id ℝ (Space n)) x := by
  have := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul θ).const_add y
  exact this

private lemma continuous_mpt (y : Space n) : Continuous fun p : ℝ × Space n => mpt y p.2 p.1 := by
  unfold mpt; fun_prop

private lemma mvar_nonneg (hδ : 0 < δ) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ mvar δ θ := by
  unfold mvar
  have : θ ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
  nlinarith

private lemma hasFDerivAt_mehlerΨ (hU : BddSmooth U) {θ : ℝ} (hθ : θ ≠ 0) (x : Space n) :
    HasFDerivAt (mehlerΨ U δ y θ) (mehlerD U δ y θ x) x := by
  have h1 := (hU.hasFDerivAt_heat (mvar δ θ) (mpt y x θ)).comp x (hasFDerivAt_mpt y θ x)
  have h2 := (h1.sub_const (heat δ U y)).const_mul θ⁻¹
  have e : mehlerΨ U δ y θ = fun x => θ⁻¹ * (heat (mvar δ θ) U (mpt y x θ) - heat δ U y) := by
    ext x; simp only [mehlerΨ]; ring
  rw [e]
  refine h2.congr_fderiv ?_
  ext v
  simp [mehlerD, hθ]

private lemma norm_mehlerD_le {C₁ : ℝ} (hC₁ : ∀ z, ‖fderiv ℝ U z‖ ≤ C₁) (θ : ℝ)
    (x : Space n) : ‖mehlerD U δ y θ x‖ ≤ C₁ :=
  norm_heat_le hC₁ _ _

private lemma continuous_mehlerD (hU : BddSmooth U) (x : Space n) :
    Continuous fun θ => mehlerD U δ y θ x := by
  obtain ⟨C₁, hC₁⟩ := hU.fderiv_bound
  exact (continuous_heat hU.continuous_fderiv hC₁).comp
    (f := fun θ => (mvar δ θ, mpt y x θ)) (by unfold mvar mpt; fun_prop)

private lemma continuousOn_mehlerΨ (hU : BddSmooth U) (x : Space n) :
    ContinuousOn (fun θ => mehlerΨ U δ y θ x) (Set.Ioc 0 1) := by
  obtain ⟨C₀, hC₀⟩ := hU.bound
  have hc := (continuous_heat hU.continuous hC₀).comp
    (f := fun θ => (mvar δ θ, mpt y x θ)) (by unfold mvar mpt; fun_prop)
  refine ((hc.sub continuous_const).continuousOn).div continuous_id.continuousOn ?_
  exact fun θ hθ => hθ.1.ne'

private lemma abs_mehlerΨ_le (hU : BddSmooth U) (hδ : 0 < δ) {C₁ K : ℝ}
    (hC₁ : ∀ z, ‖fderiv ℝ U z‖ ≤ C₁) (hK : ∀ z, |lapB (sb n) U z| ≤ K) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (x : Space n) :
    |mehlerΨ U δ y θ x| ≤ C₁ * ‖x - y‖ + K / 2 * δ := by
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hθ0 := hθ.1
  have h1 := hU.abs_heat_sub_heat_le hC₁ (mvar δ θ) (mpt y x θ) y
  have h2 := abs_heat_sub_heat_variance_le_B hU hK (mvar_nonneg hδ hθ) hδ.le y
  have e1 : ‖mpt y x θ - y‖ = θ * ‖x - y‖ := by
    simp [mpt, norm_smul, abs_of_pos hθ0]
  have e2 : |mvar δ θ - δ| = δ * θ ^ 2 := by
    rw [show mvar δ θ - δ = -(δ * θ ^ 2) by unfold mvar; ring, abs_neg,
      abs_of_nonneg (by positivity)]
  rw [e1] at h1; rw [e2] at h2
  unfold mehlerΨ
  rw [abs_div, abs_of_pos hθ0, div_le_iff₀ hθ0]
  have : |heat (mvar δ θ) U (mpt y x θ) - heat δ U y| ≤ C₁ * (θ * ‖x - y‖) + K / 2 * (δ * θ ^ 2) :=
    (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  have hθ1 := hθ.2
  have h3 : K / 2 * (δ * θ ^ 2) ≤ K / 2 * δ * θ := by
    have h4 : θ ^ 2 ≤ θ := by nlinarith
    have h5 : 0 ≤ K / 2 * δ := by positivity
    nlinarith
  have h6 : C₁ * (θ * ‖x - y‖) = C₁ * ‖x - y‖ * θ := by ring
  linarith

private lemma integrable_mehlerD (hU : BddSmooth U) (x : Space n) :
    Integrable (fun θ => mehlerD U δ y θ x) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  obtain ⟨C₁, hC₁⟩ := hU.fderiv_bound
  exact (integrable_const C₁).mono' (continuous_mehlerD hU x).aestronglyMeasurable
    (ae_of_all _ fun θ => norm_mehlerD_le hC₁ θ x)

private lemma integrable_mehlerΨ (hU : BddSmooth U) (hδ : 0 < δ) (x : Space n) :
    Integrable (fun θ => mehlerΨ U δ y θ x) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  obtain ⟨C₁, hC₁⟩ := hU.fderiv_bound
  obtain ⟨K, hK⟩ := (bddSmooth_lapB hU).bound
  refine (integrable_const (C₁ * ‖x - y‖ + K / 2 * δ)).mono'
    ((continuousOn_mehlerΨ hU x).aestronglyMeasurable measurableSet_Ioc) ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun θ hθ => by
    rw [Real.norm_eq_abs]
    exact abs_mehlerΨ_le hU hδ hC₁ (fun z => by rw [← Real.norm_eq_abs]; exact hK z) hθ x)

private lemma hasFDerivAt_mehlerP (hU : BddSmooth U) (hδ : 0 < δ) (x₀ : Space n) :
    HasFDerivAt (mehlerP U δ y) ((-δ) • ∫ θ in Set.Ioc (0 : ℝ) 1, mehlerD U δ y θ x₀) x₀ := by
  obtain ⟨C₁, hC₁⟩ := hU.fderiv_bound
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (F := fun x θ => mehlerΨ U δ y θ x)
    (F' := fun x θ => mehlerD U δ y θ x) (x₀ := x₀) (bound := fun _ => C₁) Filter.univ_mem
    (Filter.Eventually.of_forall fun x => (integrable_mehlerΨ hU hδ x).aestronglyMeasurable)
    (integrable_mehlerΨ hU hδ x₀) (integrable_mehlerD hU x₀).aestronglyMeasurable
    (ae_of_all _ fun θ x _ => norm_mehlerD_le hC₁ θ x) (integrable_const C₁)
    ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun θ hθ x _ => hasFDerivAt_mehlerΨ hU hθ.1.ne' x))
  exact h.const_mul (-δ)

private lemma fderiv_mehlerP (hU : BddSmooth U) (hδ : 0 < δ) :
    fderiv ℝ (mehlerP U δ y) =
      fun x => (-δ) • ∫ θ in Set.Ioc (0 : ℝ) 1, mehlerD U δ y θ x := by
  ext x : 1; exact (hasFDerivAt_mehlerP hU hδ x).fderiv

/-! #### The auxiliary integrals `Q f x = ∫₀¹ heat (δ(1-θ²)) f (y + θ(x-y)) dθ` -/

/-- Mehler integral of `f`. -/
private noncomputable def mehlerQ (f : Space n → ℝ) (δ : ℝ) (y : Space n) (x : Space n) : ℝ :=
  ∫ θ in Set.Ioc (0 : ℝ) 1, heat (mvar δ θ) f (mpt y x θ)

/-- Mehler integral of `f` with weight `θ`. -/
private noncomputable def mehlerQθ (f : Space n → ℝ) (δ : ℝ) (y : Space n) (x : Space n) : ℝ :=
  ∫ θ in Set.Ioc (0 : ℝ) 1, θ * heat (mvar δ θ) f (mpt y x θ)

private lemma continuous_heat_mpt {G : Space n → ℝ} {C : ℝ} (hG : Continuous G)
    (hb : ∀ z, ‖G z‖ ≤ C) (δ : ℝ) (y : Space n) :
    Continuous fun p : ℝ × Space n => heat (mvar δ p.1) G (mpt y p.2 p.1) :=
  (continuous_heat hG hb).comp (f := fun p : ℝ × Space n => (mvar δ p.1, mpt y p.2 p.1))
    (by unfold mvar mpt; fun_prop)

private lemma continuous_heat_mpt' {G : Space n → Space n →L[ℝ] ℝ} {C : ℝ} (hG : Continuous G)
    (hb : ∀ z, ‖G z‖ ≤ C) (δ : ℝ) (y : Space n) :
    Continuous fun p : ℝ × Space n => heat (mvar δ p.1) G (mpt y p.2 p.1) :=
  (continuous_heat hG hb).comp (f := fun p : ℝ × Space n => (mvar δ p.1, mpt y p.2 p.1))
    (by unfold mvar mpt; fun_prop)

private lemma integrable_heat_mpt {f : Space n → ℝ} (hf : BddSmooth f) (w : ℝ → ℝ)
    (hw : Continuous w)
    {B : ℝ} (hB : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, |w θ| ≤ B) (x : Space n) :
    Integrable (fun θ => w θ * heat (mvar δ θ) f (mpt y x θ))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := hf.bound
  have hc := (continuous_heat_mpt hf.continuous hC δ y).comp
    (continuous_id.prodMk (continuous_const (y := x)))
  refine (integrable_const (B * C)).mono' (hw.mul hc).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun θ hθ => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (hB θ hθ) (norm_heat_le hC _ _) (norm_nonneg _)
    ((abs_nonneg _).trans (hB θ hθ))

private lemma hasFDerivAt_mehlerQ {f : Space n → ℝ} (hf : BddSmooth f) (x₀ : Space n) :
    HasFDerivAt (mehlerQ f δ y)
      (∫ θ in Set.Ioc (0 : ℝ) 1, θ • heat (mvar δ θ) (fderiv ℝ f) (mpt y x₀ θ)) x₀ := by
  obtain ⟨C₀, hC₀⟩ := hf.bound
  obtain ⟨C₁, hC₁⟩ := hf.fderiv_bound
  have hc1 := continuous_heat_mpt' hf.continuous_fderiv hC₁ δ y
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (F := fun x θ => heat (mvar δ θ) f (mpt y x θ))
    (F' := fun x θ => θ • heat (mvar δ θ) (fderiv ℝ f) (mpt y x θ)) (x₀ := x₀)
    (bound := fun _ => C₁) Filter.univ_mem ?_ ?_ ?_ ?_ (integrable_const C₁) ?_
  · exact Filter.Eventually.of_forall fun x => (((continuous_heat_mpt hf.continuous hC₀ δ y).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  · simpa using integrable_heat_mpt (δ := δ) (y := y) hf (fun _ => 1) continuous_const
      (B := 1) (fun θ _ => by simp) x₀
  · exact (continuous_id.smul (hc1.comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun θ hθ x _ => ?_)
    refine ((heat (mvar δ θ) (fderiv ℝ f) (mpt y x θ)).opNorm_smul_le θ).trans ?_
    rw [Real.norm_of_nonneg hθ.1.le]
    calc θ * ‖heat (mvar δ θ) (fderiv ℝ f) (mpt y x θ)‖ ≤ 1 * C₁ :=
          mul_le_mul hθ.2 (norm_heat_le hC₁ _ _) (norm_nonneg _) zero_le_one
      _ = C₁ := one_mul _
  · refine ae_of_all _ fun θ x _ => ?_
    have h1 := (hf.hasFDerivAt_heat (mvar δ θ) (mpt y x θ)).comp x (hasFDerivAt_mpt y θ x)
    refine h1.congr_fderiv ?_
    ext v
    simp

private lemma fderiv_mehlerQ_apply {f : Space n → ℝ} (hf : BddSmooth f) (x v : Space n) :
    fderiv ℝ (mehlerQ f δ y) x v = mehlerQθ (fun p => fderiv ℝ f p v) δ y x := by
  obtain ⟨C₁, hC₁⟩ := hf.fderiv_bound
  rw [(hasFDerivAt_mehlerQ hf x).fderiv, ContinuousLinearMap.integral_apply]
  · unfold mehlerQθ
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [smul_apply, smul_eq_mul]
    rw [heat_apply_clm hf.continuous_fderiv hC₁]
  · have hc1 := continuous_heat_mpt' hf.continuous_fderiv hC₁ δ y
    refine (integrable_const C₁).mono'
      (continuous_id.smul (hc1.comp
          (continuous_id.prodMk continuous_const))).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun θ hθ => ?_)
    refine ((heat (mvar δ θ) (fderiv ℝ f) (mpt y x θ)).opNorm_smul_le θ).trans ?_
    rw [Real.norm_of_nonneg hθ.1.le]
    calc θ * ‖heat (mvar δ θ) (fderiv ℝ f) (mpt y x θ)‖ ≤ 1 * C₁ :=
          mul_le_mul hθ.2 (norm_heat_le hC₁ _ _) (norm_nonneg _) zero_le_one
      _ = C₁ := one_mul _

private lemma contDiff_one_mehlerQ {f : Space n → ℝ} (hf : BddSmooth f) :
    ContDiff ℝ 1 (mehlerQ f δ y) := by
  obtain ⟨C₁, hC₁⟩ := hf.fderiv_bound
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨_, ?_, hasFDerivAt_mehlerQ hf⟩
  have hc1 := continuous_heat_mpt' hf.continuous_fderiv hC₁ δ y
  refine continuous_of_dominated (bound := fun _ => C₁) (fun x => ?_) (fun x => ?_)
    (integrable_const C₁) (ae_of_all _ fun θ => ?_)
  · exact (continuous_id.smul (hc1.comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun θ hθ => ?_)
    refine ((heat (mvar δ θ) (fderiv ℝ f) (mpt y x θ)).opNorm_smul_le θ).trans ?_
    rw [Real.norm_of_nonneg hθ.1.le]
    calc θ * ‖heat (mvar δ θ) (fderiv ℝ f) (mpt y x θ)‖ ≤ 1 * C₁ :=
          mul_le_mul hθ.2 (norm_heat_le hC₁ _ _) (norm_nonneg _) zero_le_one
      _ = C₁ := one_mul _
  · exact (continuous_const (y := θ)).smul (hc1.comp (f := fun x : Space n => (θ, x)) (by fun_prop))

private lemma fderiv_mehlerP_apply (hU : BddSmooth U) (hδ : 0 < δ) (x v : Space n) :
    fderiv ℝ (mehlerP U δ y) x v = -δ * mehlerQ (fun p => fderiv ℝ U p v) δ y x := by
  obtain ⟨C₁, hC₁⟩ := hU.fderiv_bound
  rw [fderiv_mehlerP hU hδ]
  simp only [smul_apply, smul_eq_mul]
  rw [ContinuousLinearMap.integral_apply (integrable_mehlerD hU x)]
  congr 1
  unfold mehlerQ
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  exact heat_apply_clm hU.continuous_fderiv hC₁ _ _ v

private lemma contDiff_mehlerP (hU : BddSmooth U) (hδ : 0 < δ) : ContDiff ℝ 2 (mehlerP U δ y) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun x => (hasFDerivAt_mehlerP hU hδ x).differentiableAt, by simp, ?_⟩
  rw [contDiff_clm_apply_iff]
  intro v
  have e : (fun x => fderiv ℝ (mehlerP U δ y) x v) =
      fun x => -δ * mehlerQ (fun p => fderiv ℝ U p v) δ y x :=
    funext fun x => fderiv_mehlerP_apply hU hδ x v
  rw [e]
  exact contDiff_const.mul (contDiff_one_mehlerQ (hU.dir v))

private lemma heat_finset_sum {ι : Type*} (S : Finset ι) {f : ι → Space n → ℝ}
    (hf : ∀ i, BddSmooth (f i)) (s : ℝ) (z : Space n) :
    heat s (fun p => ∑ i ∈ S, f i p) z = ∑ i ∈ S, heat s (f i) z := by
  unfold heat
  rw [← integral_finsetSum]
  intro i _
  obtain ⟨C, hC⟩ := (hf i).bound
  exact integrable_heat_integrand (hf i).continuous hC s z

private lemma mehlerQθ_sum (hU : BddSmooth U) (x : Space n) :
    ∑ i, mehlerQθ (fun p => fderiv ℝ (fun z => fderiv ℝ U z (sb n i)) p (sb n i)) δ y x =
      mehlerQθ (lapB (sb n) U) δ y x := by
  unfold mehlerQθ
  rw [← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only
    rw [← Finset.mul_sum, ← heat_finset_sum _ (fun i => (hU.dir (sb n i)).dir (sb n i))]
    rfl
  · intro i _
    exact integrable_heat_mpt ((hU.dir (sb n i)).dir (sb n i)) id continuous_id (B := 1)
      (fun θ hθ => by rw [id, abs_of_pos hθ.1]; exact hθ.2) x

/-- **The Mehler solution solves the tether equation**: `δ ΔP - DP(x - y) = δ (U - heat δ U y)`. -/
private lemma mehlerP_ou (hU : BddSmooth U) (hδ : 0 < δ) (x : Space n) :
    δ * lapB (sb n) (mehlerP U δ y) x - fderiv ℝ (mehlerP U δ y) x (x - y) =
      δ * (U x - heat δ U y) := by
  -- the Laplacian of `P`
  have hlap : lapB (sb n) (mehlerP U δ y) x =
      -δ * mehlerQθ (lapB (sb n) U) δ y x := by
    unfold lapB
    have e : ∀ i, (fun z => fderiv ℝ (mehlerP U δ y) z (sb n i)) =
        fun z => -δ * mehlerQ (fun p => fderiv ℝ U p (sb n i)) δ y z := fun i =>
      funext fun z => fderiv_mehlerP_apply hU hδ z (sb n i)
    simp_rw [e]
    have e2 : ∀ i, fderiv ℝ (fun z => -δ * mehlerQ (fun p => fderiv ℝ U p (sb n i)) δ y z) x
        (sb n i) = -δ * mehlerQθ (fun p => fderiv ℝ (fun z => fderiv ℝ U z (sb n i)) p (sb n i))
          δ y x := by
      intro i
      rw [fderiv_const_mul ((contDiff_one_mehlerQ (hU.dir (sb n i))).differentiable
        (by norm_num) x)]
      simp only [smul_apply, smul_eq_mul]
      rw [fderiv_mehlerQ_apply (hU.dir (sb n i))]
    simp_rw [e2, ← Finset.mul_sum, mehlerQθ_sum hU x]
    rfl
  rw [hlap, fderiv_mehlerP_apply hU hδ]
  -- combine into one integral
  set v := x - y with hv
  have hint1 := integrable_heat_mpt (δ := δ) (y := y) (hU.dir v) (fun _ => 1) continuous_const
    (B := 1) (fun θ _ => by simp) x
  have hint2 := integrable_heat_mpt (δ := δ) (y := y) (bddSmooth_lapB hU) id continuous_id (B := 1)
    (fun θ hθ => by rw [id, abs_of_pos hθ.1]; exact hθ.2) x
  simp only [one_mul] at hint1
  simp only [id] at hint2
  have hcomb : mehlerQ (fun p => fderiv ℝ U p v) δ y x - δ * mehlerQθ (lapB (sb n) U) δ y x =
      ∫ θ in (0 : ℝ)..1, (heat (mvar δ θ) (fun z => fderiv ℝ U z v) (mpt y x θ) -
        δ * (θ * heat (mvar δ θ) (lapB (sb n) U) (mpt y x θ))) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_sub hint1 (hint2.const_mul δ),
      integral_const_mul]
    rfl
  have hcong : (∫ θ in (0 : ℝ)..1, (heat (mvar δ θ) (fun z => fderiv ℝ U z v) (mpt y x θ) -
        δ * (θ * heat (mvar δ θ) (lapB (sb n) U) (mpt y x θ)))) =
      ∫ θ in (0 : ℝ)..1, (heat (δ * (1 - θ ^ 2)) (fun z => fderiv ℝ U z v) (y + θ • v) -
        δ * θ * heat (δ * (1 - θ ^ 2)) (lapB (sb n) U) (y + θ • v)) :=
    intervalIntegral.integral_congr fun θ _ => by simp only [mvar, mpt, hv]; ring
  -- fundamental theorem of calculus along the Mehler path
  obtain ⟨C₀, hC₀⟩ := hU.bound
  obtain ⟨C₁, hC₁⟩ := (hU.dir v).bound
  obtain ⟨K, hK⟩ := (bddSmooth_lapB hU).bound
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := 1)
    (f := fun θ => heat (δ * (1 - θ ^ 2)) U (y + θ • v)) zero_le_one
    (((continuous_heat hU.continuous hC₀).comp
      (f := fun θ : ℝ => (δ * (1 - θ ^ 2), y + θ • v)) (by fun_prop)).continuousOn)
    (fun θ hθ => hasDerivAt_heat_mehler_B hU hδ y v hθ.1 hθ.2)
    ((((continuous_heat (hU.dir v).continuous hC₁).comp
      (f := fun θ : ℝ => (δ * (1 - θ ^ 2), y + θ • v)) (by fun_prop)).sub
      ((continuous_const.mul continuous_id).mul ((continuous_heat
          (bddSmooth_lapB hU).continuous hK).comp
      (f := fun θ : ℝ => (δ * (1 - θ ^ 2), y + θ • v)) (by fun_prop)))).intervalIntegrable 0 1)
  have hend : mehlerQ (fun p => fderiv ℝ U p v) δ y x - δ * mehlerQθ (lapB (sb n) U) δ y x =
      U x - heat δ U y := by
    rw [hcomb, hcong, hftc]
    simp [hv, heat_zero]
  linear_combination δ * hend

/-! #### Bounds for the Mehler solution -/

private lemma volume_Ioc_01 : volume.real (Set.Ioc (0 : ℝ) 1) = 1 := by simp

private lemma abs_setIntegral_Ioc_le {g : ℝ → ℝ} {C : ℝ} (hg : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, |g θ| ≤ C) :
    |∫ θ in Set.Ioc (0 : ℝ) 1, g θ| ≤ C := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc (0 : ℝ) 1)
    (f := g) (C := C) (by simp) (fun θ hθ => by rw [Real.norm_eq_abs]; exact hg θ hθ)
  rw [volume_Ioc_01, mul_one, Real.norm_eq_abs] at this
  exact this

private lemma abs_mehlerQ_le {f : Space n → ℝ} {C : ℝ} (hC : ∀ z, |f z| ≤ C) (x : Space n) :
    |mehlerQ f δ y x| ≤ C :=
  abs_setIntegral_Ioc_le fun θ _ => by
    rw [← Real.norm_eq_abs]; exact norm_heat_le (fun z => by rw [Real.norm_eq_abs]; exact hC z) _ _

private lemma abs_mehlerQθ_le {f : Space n → ℝ} {C : ℝ} (hC : ∀ z, |f z| ≤ C) (x : Space n) :
    |mehlerQθ f δ y x| ≤ C :=
  abs_setIntegral_Ioc_le fun θ hθ => by
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    rw [abs_mul, abs_of_pos hθ.1]
    have := norm_heat_le (f := f) (fun z => (Real.norm_eq_abs _).le.trans (hC z)) (mvar δ θ)
      (mpt y x θ)
    rw [Real.norm_eq_abs] at this
    calc θ * |heat (mvar δ θ) f (mpt y x θ)| ≤ 1 * C :=
          mul_le_mul hθ.2 this (abs_nonneg _) zero_le_one
      _ = C := one_mul _

private lemma fderiv_dir_apply {g : Space n → ℝ} (hg : ContDiff ℝ 2 g) (p v w : Space n) :
    fderiv ℝ (fun z => fderiv ℝ g z w) p v = fderiv ℝ (fderiv ℝ g) p v w := by
  have hfd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p (hfd p).hasFDerivAt
  rw [show (fun z => fderiv ℝ g z w) = (ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ g from rfl,
    h.fderiv]
  rfl

private lemma norm_fderiv_fderiv_le_of_dir {g : Space n → ℝ} (hg : ContDiff ℝ 2 g) {K : ℝ}
    (hK : 0 ≤ K)
    (h : ∀ z v w, |fderiv ℝ (fun z => fderiv ℝ g z w) z v| ≤ K * ‖v‖ * ‖w‖) (z : Space n) :
    ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [← fderiv_dir_apply hg, Real.norm_eq_abs]
  exact h z v w

private lemma abs_dir_dir_le {g : Space n → ℝ} (hg : ContDiff ℝ 2 g) {C : ℝ}
    (hC : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ C) (z v w : Space n) :
    |fderiv ℝ (fun z => fderiv ℝ g z w) z v| ≤ C * ‖v‖ * ‖w‖ := by
  rw [fderiv_dir_apply hg, ← Real.norm_eq_abs]
  have hC0 : 0 ≤ C := (ContinuousLinearMap.opNorm_nonneg _).trans (hC z)
  calc ‖fderiv ℝ (fderiv ℝ g) z v w‖ ≤ ‖fderiv ℝ (fderiv ℝ g) z v‖ * ‖w‖ :=
        (fderiv ℝ (fderiv ℝ g) z v).le_opNorm w
    _ ≤ (C * ‖v‖) * ‖w‖ := by
        gcongr
        exact ((fderiv ℝ (fderiv ℝ g) z).le_opNorm v).trans (by gcongr; exact hC z)

private lemma abs_mehlerP_le (hU : BddSmooth U) (hδ : 0 < δ) {C₁ K : ℝ}
    (hC₁ : ∀ z, ‖fderiv ℝ U z‖ ≤ C₁) (hK : ∀ z, |lapB (sb n) U z| ≤ K) (x : Space n) :
    |mehlerP U δ y x| ≤ δ * (C₁ * ‖x - y‖ + K / 2 * δ) := by
  unfold mehlerP
  rw [abs_mul, abs_neg, abs_of_pos hδ]
  gcongr
  exact abs_setIntegral_Ioc_le fun θ hθ => abs_mehlerΨ_le hU hδ hC₁ hK hθ x

private lemma norm_fderiv_mehlerP_le (hU : BddSmooth U) (hδ : 0 < δ) {C₁ : ℝ}
    (hC₁ : ∀ z, ‖fderiv ℝ U z‖ ≤ C₁) (x : Space n) :
    ‖fderiv ℝ (mehlerP U δ y) x‖ ≤ δ * C₁ := by
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_mehlerP_apply hU hδ, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hδ, mul_assoc]
  gcongr
  exact abs_mehlerQ_le (fun z => by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ U z).le_opNorm v).trans (by gcongr; exact hC₁ z)) x

private lemma norm_fderiv2_mehlerP_le (hU : BddSmooth U) (hδ : 0 < δ) {C₂ : ℝ}
    (hC₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ U) z‖ ≤ C₂) (x : Space n) :
    ‖fderiv ℝ (fderiv ℝ (mehlerP U δ y)) x‖ ≤ δ * C₂ := by
  have hC₂0 : 0 ≤ C₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hC₂ 0)
  have hU2 : ContDiff ℝ 2 U := contDiff_infty.1 hU.1 2
  refine norm_fderiv_fderiv_le_of_dir (contDiff_mehlerP hU hδ) (by positivity)
    (fun z v w => ?_) x
  have e : (fun z => fderiv ℝ (mehlerP U δ y) z w) =
      fun z => -δ * mehlerQ (fun p => fderiv ℝ U p w) δ y z :=
    funext fun z => fderiv_mehlerP_apply hU hδ z w
  rw [e, fderiv_const_mul ((contDiff_one_mehlerQ (hU.dir w)).differentiable (by norm_num) z)]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_mehlerQ_apply (hU.dir w), abs_mul, abs_neg, abs_of_pos hδ, mul_assoc, mul_assoc]
  gcongr
  rw [← mul_assoc]
  exact abs_mehlerQθ_le (fun p => abs_dir_dir_le hU2 hC₂ p v w) z

/-- Gaussian weights absorb a linear factor. -/
private lemma integrable_mx_mul_one_add (hδ : 0 < δ) (y : Space n) :
    Integrable fun x => mx δ y x * (1 + ‖x - y‖) := by
  set c : ℝ := (2 * π * δ) ^ (-(n : ℝ) / 2)
  set L : ℝ := 2 ^ (n + 3) * ((n + 3).factorial * (2 * δ) ^ (n + 3) * Real.exp (1 / (2 * δ)))
  refine (integrable_of_poly_decay (g := fun x => mx δ y x * (1 + ‖x - y‖))
    (C := c * (1 + ‖y‖) ^ (n + 2) * L)
    (((contDiff_mx hδ y).continuous.mul (continuous_const.add
      (continuous_id.sub continuous_const).norm)).aestronglyMeasurable) fun x => ?_).1
  rw [finrank_space]
  have hpoly : (1 + ‖x‖) ^ (n + 2) ≤ (1 + ‖y‖) ^ (n + 2) * (1 + ‖x - y‖) ^ (n + 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (one_add_norm_le_mul x y) _
  have hexp := one_add_pow_mul_exp_le hδ (n + 3) (norm_nonneg (x - y))
  rw [norm_mul, Real.norm_of_nonneg (mx_pos hδ y x).le,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x - y‖), mx_eq hδ]
  calc (1 + ‖x‖) ^ (n + 2) * (c * Real.exp (-‖x - y‖ ^ 2 / (2 * δ)) * (1 + ‖x - y‖))
      ≤ ((1 + ‖y‖) ^ (n + 2) * (1 + ‖x - y‖) ^ (n + 2)) *
          (c * Real.exp (-‖x - y‖ ^ 2 / (2 * δ)) * (1 + ‖x - y‖)) := by gcongr
    _ = c * (1 + ‖y‖) ^ (n + 2) * ((1 + ‖x - y‖) ^ (n + 3) *
          Real.exp (-‖x - y‖ ^ 2 / (2 * δ))) := by ring
    _ ≤ _ := by gcongr

private lemma aestronglyMeasurable_integral_Ioc {G : Space n → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Ioc (0 : ℝ) 1)) :
    AEStronglyMeasurable (fun z => ∫ θ in Set.Ioc (0 : ℝ) 1, G z θ) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry G)
      ((volume : Measure (Space n)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [show (volume : Measure
        (Space n)) = volume.restrict Set.univ from Measure.restrict_univ.symm,
      Measure.prod_restrict]
    exact hG.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioc)
  exact hmeas.integral_prod_right'

/-- Swapping the Mehler parameter integral with a space integral. -/
private lemma integral_swap_Ioc {G : Space n → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Ioc (0 : ℝ) 1))
    {w : Space n → ℝ} (hw : Integrable w) (hb : ∀ z, ∀ θ ∈ Set.Ioc (0 : ℝ) 1, |G z θ| ≤ w z) :
    ∫ z, ∫ θ in Set.Ioc (0 : ℝ) 1, G z θ = ∫ θ in Set.Ioc (0 : ℝ) 1, ∫ z, G z θ := by
  refine integral_integral_swap ?_
  have hmeas : AEStronglyMeasurable (Function.uncurry G)
      ((volume : Measure (Space n)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [show (volume : Measure
        (Space n)) = volume.restrict Set.univ from Measure.restrict_univ.symm,
      Measure.prod_restrict]
    exact hG.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioc)
  refine (hw.mul_prod (integrable_const (1 : ℝ))).mono' hmeas ?_
  rw [show (volume : Measure (Space n)) = volume.restrict Set.univ from Measure.restrict_univ.symm,
    Measure.prod_restrict]
  refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)).2 (ae_of_all _ ?_)
  rintro ⟨z, θ⟩ ⟨-, hθ⟩
  simp only [Function.uncurry_apply_pair, mul_one, Real.norm_eq_abs]
  exact hb z θ hθ

/-- The Mehler solution has zero mass against the Maxwellian. -/
private lemma integral_mx_mul_mehlerP (hU : BddSmooth U) (hδ : 0 < δ) :
    ∫ x, mx δ y x * mehlerP U δ y x = 0 := by
  obtain ⟨C₀, hC₀⟩ := hU.bound
  obtain ⟨C₁, hC₁⟩ := hU.fderiv_bound
  obtain ⟨K, hK⟩ := (bddSmooth_lapB hU).bound
  have hK' : ∀ z, |lapB (sb n) U z| ≤ K := fun z => by rw [← Real.norm_eq_abs]; exact hK z
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have e1 : (fun x => mx δ y x * mehlerP U δ y x) =
      fun x => -δ * ∫ θ in Set.Ioc (0 : ℝ) 1, mx δ y x * mehlerΨ U δ y θ x := by
    ext x; unfold mehlerP; rw [integral_const_mul]; ring
  rw [e1, integral_const_mul]
  have hswap := integral_swap_Ioc (G := fun x θ => mx δ y x * mehlerΨ U δ y θ x)
    (w := fun x => (C₁ + K / 2 * δ) * (mx δ y x * (1 + ‖x - y‖))) ?_
    ((integrable_mx_mul_one_add hδ y).const_mul _) ?_
  · rw [hswap]
    have hinner : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∫ x, mx δ y x * mehlerΨ U δ y θ x = 0 := by
      intro θ hθ
      have hc : Continuous fun x => heat (mvar δ θ) U (mpt y x θ) :=
        (continuous_heat hU.continuous hC₀).comp (f := fun x => (mvar δ θ, mpt y x θ))
          (by unfold mpt; fun_prop)
      have e2 : (fun x => mx δ y x * mehlerΨ U δ y θ x) = fun x =>
          θ⁻¹ * (mx δ y x * heat (mvar δ θ) U (mpt y x θ)) - θ⁻¹ * heat δ U y * mx δ y x := by
        ext x; unfold mehlerΨ; ring
      rw [e2, integral_sub ((integrable_mx_mul hδ y hc (C := C₀) fun z =>
          norm_heat_le hC₀ _ _).const_mul _) ((integrable_mx hδ y).const_mul _),
        integral_const_mul, integral_const_mul, integral_mx_mul hδ y hc, integral_mx hδ]
      have h3 : heat δ (fun x => heat (mvar δ θ) U (mpt y x θ)) y = heat δ U y := by
        unfold heat
        have := integral_heat_affine (V := Space n) hU.continuous hC₀
          (mvar_nonneg hδ hθ) y (θ * Real.sqrt δ)
        rw [show (θ * Real.sqrt δ) ^ 2 + mvar δ θ = δ by
          rw [mul_pow, Real.sq_sqrt hδ.le]; unfold mvar; ring] at this
        unfold heat at this
        rw [← this]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only [mpt, add_sub_cancel_left, smul_smul]
      rw [h3]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hinner]
    simp
  · refine ContinuousOn.mul ((contDiff_mx hδ y).continuous.comp continuous_fst).continuousOn ?_
    obtain ⟨C₀, hC₀⟩ := hU.bound
    have hc := (continuous_heat hU.continuous hC₀).comp
      (f := fun p : Space n × ℝ => (mvar δ p.2, mpt y p.1 p.2)) (by unfold mvar mpt; fun_prop)
    refine ((hc.sub continuous_const).continuousOn).div continuous_snd.continuousOn ?_
    rintro ⟨x, θ⟩ ⟨-, hθ⟩
    exact hθ.1.ne'
  · intro x θ hθ
    rw [abs_mul, abs_of_pos (mx_pos hδ y x)]
    have hΨ := abs_mehlerΨ_le (y := y) hU hδ hC₁ hK' hθ x
    have hm := mx_pos hδ y x
    calc mx δ y x * |mehlerΨ U δ y θ x| ≤ mx δ y x * (C₁ * ‖x - y‖ + K / 2 * δ) := by gcongr
      _ ≤ (C₁ + K / 2 * δ) * (mx δ y x * (1 + ‖x - y‖)) := by
        have ha : 0 ≤ K / 2 * δ := by positivity
        have h1 : 0 ≤ mx δ y x * C₁ := mul_nonneg hm.le hC₁0
        have h2 : 0 ≤ mx δ y x * (K / 2 * δ) * ‖x - y‖ :=
          mul_nonneg (mul_nonneg hm.le ha) (norm_nonneg _)
        nlinarith

end Mehler

/-! ### Time derivatives of bounded smooth fields -/

private lemma BoundedSmooth.const_mul' {q : Space n → ℝ → ℝ} (hq : BoundedSmooth q) (c : ℝ) :
    BoundedSmooth fun z s => c * q z s := by
  refine ⟨contDiff_const.mul hq.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hq.2 k
  refine ⟨‖c‖ * C, fun p => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun p : Space n × ℝ => c • q p.1 p.2) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (a := c) (i := k)
    ((contDiff_infty.1 hq.1 k).contDiffAt (x := p))]
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hC p) (norm_nonneg _))

private lemma hasDerivAt_time {q : Space n → ℝ → ℝ} (hq : BoundedSmooth q) (z : Space n) (s : ℝ) :
    HasDerivAt (fun s => q z s)
      (fderiv ℝ (fun p : Space n × ℝ => q p.1 p.2) (z, s) ((0 : Space n), (1 : ℝ))) s := by
  have h1 : HasDerivAt (fun s : ℝ => (z, s)) ((0 : Space n), (1 : ℝ)) s :=
    (hasDerivAt_const s z).prodMk (hasDerivAt_id s)
  exact ((hq.1.differentiable (by simp)) (z, s)).hasFDerivAt.comp_hasDerivAt s h1

/-- The time derivative of a bounded smooth field is bounded smooth. -/
private lemma BoundedSmooth.timeDeriv {q : Space n → ℝ → ℝ} (hq : BoundedSmooth q) :
    BoundedSmooth fun z s => deriv (fun s => q z s) s := by
  set Q : Space n × ℝ → ℝ := fun p => q p.1 p.2
  set L : (Space n × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : Space n), (1 : ℝ))
  have e : (fun p : Space n × ℝ => deriv (fun s => q p.1 s) p.2) = L ∘ fderiv ℝ Q := by
    ext p; exact (hasDerivAt_time hq p.1 p.2).deriv
  have hQ1 : ContDiff ℝ ∞ (fderiv ℝ Q) := hq.1.fderiv_right (m := ∞) (by simp)
  refine ⟨?_, fun k => ?_⟩
  · change ContDiff ℝ ∞ (fun p : Space n × ℝ => deriv (fun s => q p.1 s) p.2)
    rw [e]; exact L.contDiff.comp hQ1
  · obtain ⟨C, hC⟩ := hq.2 (k + 1)
    refine ⟨‖L‖ * C, fun p => ?_⟩
    change ‖iteratedFDeriv ℝ k (fun p : Space n × ℝ => deriv (fun s => q p.1 s) p.2) p‖ ≤ _
    rw [e]
    refine (L.norm_iteratedFDeriv_comp_left (hQ1.contDiffAt) (by exact_mod_cast le_top)).trans ?_
    gcongr
    rw [norm_iteratedFDeriv_fderiv]
    exact hC p

/-- Differentiating Gaussian smoothing in an external time parameter. -/
private lemma hasDerivAt_heat_time {q : Space n → ℝ → ℝ} (hq : BoundedSmooth q) (δ : ℝ)
    (y : Space n)
    (t : ℝ) :
    HasDerivAt (fun s => heat δ (fun z => q z s) y)
      (heat δ (fun z => deriv (fun s => q z s) t) y) t := by
  obtain ⟨C₀, hC₀⟩ := hq.slice_bound 0
  obtain ⟨C₁, hC₁⟩ := hq.timeDeriv.slice_bound 0
  simp only [norm_iteratedFDeriv_zero] at hC₀ hC₁
  have hc : Continuous fun p : Space n × ℝ => q p.1 p.2 := hq.1.continuous
  have hc' : Continuous fun p : Space n × ℝ => deriv (fun s => q p.1 s) p.2 :=
    hq.timeDeriv.1.continuous
  unfold heat
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ProbabilityTheory.stdGaussian (Space n))
    (F := fun s w => q (y + Real.sqrt δ • w) s)
    (F' := fun s w => deriv (fun s => q (y + Real.sqrt δ • w) s) s) (x₀ := t)
    (bound := fun _ => C₁) Filter.univ_mem
    (Filter.Eventually.of_forall fun s =>
      (hc.comp (f := fun w : Space n => (y + Real.sqrt δ • w, s))
          (by fun_prop)).aestronglyMeasurable)
    ((integrable_const C₀).mono'
      (hc.comp (f := fun w : Space n => (y + Real.sqrt δ • w, t))
          (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun w => hC₀ t _))
    ((hc'.comp (f := fun w : Space n => (y + Real.sqrt δ • w, t))
        (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun w s _ => hC₁ s _) (integrable_const C₁)
    (ae_of_all _ fun w s _ => by
      rw [(hasDerivAt_time hq _ s).deriv]; exact hasDerivAt_time hq _ s)
  exact this.2

/-! ### The second-order coefficient -/

/-- The potential `V = -r/η`. -/
private noncomputable def potV (η : ℝ) (r : Space n → ℝ → ℝ) (t : ℝ) (z : Space n) : ℝ :=
  -(η⁻¹) * r z t

/-- Its time derivative `U = ∂ₜV`. -/
private noncomputable def potU (η : ℝ) (r : Space n → ℝ → ℝ) (t : ℝ) (z : Space n) : ℝ :=
  -(η⁻¹) * deriv (fun s => r z s) t

/-- The squared gradient `∑ᵢ (∂ᵢ f)²`. -/
private noncomputable def gradSq (f : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i, fderiv ℝ f x (sb n i) ^ 2

/-- The candidate second-order coefficient divided by the Maxwellian. -/
private noncomputable def coeffTwo (η : ℝ) (r : Space n → ℝ → ℝ) (δ : ℝ) (y : Space n) (t : ℝ)
    (x : Space n) : ℝ :=
  (δ ^ 2)⁻¹ * ((potV η r t x ^ 2 / 2 - heat δ (potV η r t) y * potV η r t x) +
    mehlerP (potU η r t) δ y x +
    (heat δ (potV η r t) y ^ 2 - heat δ (fun z => potV η r t z ^ 2) y / 2))

private lemma BoundedSmooth.potV {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (η t : ℝ) :
    BddSmooth (potV η r t) :=
  (hr.slice t).const_mul _

private lemma BoundedSmooth.potU {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (η t : ℝ) :
    BddSmooth (potU η r t) :=
  (hr.timeDeriv.slice t).const_mul _

private lemma fderiv_potV_apply {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (η t : ℝ)
    (x v : Space n) :
    fderiv ℝ (potV η r t) x v = -(η⁻¹) * fderiv ℝ (fun z => r z t) x v := by
  unfold potV
  rw [fderiv_const_mul ((hr.slice t).differentiable x)]
  rfl

private lemma lapB_potV {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (η t : ℝ) (x : Space n) :
    lapB (sb n) (potV η r t) x = -(η⁻¹) * lapB (sb n) (fun z => r z t) x :=
  lapB_const_mul _ (contDiff_infty.1 (hr.slice t).1 2) x

/-- The obstacle velocity is the gradient of the potential: `DV(ṽ) = |∇V|²`. -/
private lemma fderiv_potV_obstacleVelocity {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (η t : ℝ)
    (x : Space n) :
    fderiv ℝ (potV η r t) x (obstacleVelocity η r x t) = gradSq (potV η r t) x := by
  unfold obstacleVelocity gradSq
  rw [gradient_eq_sum, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, fderiv_potV_apply hr]
  simp only [smul_eq_mul]
  ring

private lemma fderiv_mx_obstacleVelocity {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) {η δ : ℝ}
    (hδ : 0 < δ) (y : Space n) (t : ℝ) (x : Space n) :
    fderiv ℝ (mx δ y) x (obstacleVelocity η r x t) =
      -(mx δ y x / δ) * fderiv ℝ (potV η r t) x (x - y) := by
  rw [fderiv_mx_apply hδ, obstacleVelocity, inner_smul_right, inner_gradient_eq,
    fderiv_potV_apply hr]

private lemma deriv_potV_time {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (η : ℝ) (z : Space n)
    (t : ℝ) : HasDerivAt (fun s => potV η r s z) (potU η r t z) t := by
  have h := (hasDerivAt_time hr z t).const_mul (-(η⁻¹))
  unfold potV potU
  rw [(hasDerivAt_time hr z t).deriv]
  exact h

/-- **The source of the second-order equation**: the transport of `f₁`. -/
private lemma transport_coeff_one {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ} (hr : BoundedSmooth r)
    (hcoeff : IsCoefficientHierarchy η r F) {δ : ℝ} (hδ : 0 < δ) (y : Space n) (t : ℝ)
    (x : Space n) :
    transportOperator η r (F δ 1) x y t = mx δ y x *
      (δ⁻¹ * (potU η r t x - heat δ (potU η r t) y) + δ⁻¹ * gradSq (potV η r t) x +
        δ⁻¹ * (potV η r t x - heat δ (potV η r t) y) *
          (lapB (sb n) (potV η r t) x - δ⁻¹ * fderiv ℝ (potV η r t) x (x - y))) := by
  have h1 : ∀ s, (fun x => F δ 1 x y s) =
      fun x => mx δ y x * (δ⁻¹ * (potV η r s x - heat δ (potV η r s) y)) :=
    fun s => coeff_one_eq hr hcoeff hδ y s
  set W := heat δ (potV η r t) y with hW
  have hVs := hr.potV η t
  have hm : ContDiff ℝ 2 (mx δ y) := contDiff_infty.1 (contDiff_mx hδ y) 2
  have hmd : Differentiable ℝ (mx δ y) := hm.differentiable (by norm_num)
  have hg1d : Differentiable ℝ fun z => δ⁻¹ * (potV η r t z - W) :=
    (hVs.differentiable.sub_const W).const_mul _
  have hd1 : DifferentiableAt ℝ (fun z => F δ 1 z y t) x := by
    rw [h1 t]; exact (hmd.mul hg1d) x
  have hr2 : ContDiff ℝ 2 (fun z => r z t) := contDiff_infty.1 (hr.slice t).1 2
  rw [transportOperator_eq hd1 hr2]
  -- the time derivative
  have hq := hr.const_mul' (-(η⁻¹))
  have hheat := hasDerivAt_heat_time hq δ y t
  have hUeq : (fun z => deriv (fun s => -(η⁻¹) * r z s) t) = potU η r t := by
    ext z; exact (deriv_potV_time hr η z t).deriv
  rw [hUeq] at hheat
  have htime : HasDerivAt (fun s => F δ 1 x y s)
      (mx δ y x * (δ⁻¹ * (potU η r t x - heat δ (potU η r t) y))) t := by
    have e : (fun s => F δ 1 x y s) =
        fun s => mx δ y x * (δ⁻¹ * (potV η r s x - heat δ (potV η r s) y)) :=
      funext fun s => congrFun (h1 s) x
    rw [e]
    exact (((deriv_potV_time hr η x t).sub hheat).const_mul δ⁻¹).const_mul (mx δ y x)
  rw [htime.deriv, h1 t]
  -- the spatial derivative
  rw [fderiv_mul_apply' hmd hg1d, fderiv_mx_obstacleVelocity hr hδ y t x]
  have hDg : ∀ v, fderiv ℝ (fun z => δ⁻¹ * (potV η r t z - W)) x v =
      δ⁻¹ * fderiv ℝ (potV η r t) x v := by
    intro v
    rw [fderiv_const_mul ((hVs.differentiable.sub_const W) x), fderiv_sub_const]
    rfl
  rw [hDg, fderiv_potV_obstacleVelocity hr]
  have hlap := lapB_potV hr η t x
  have hF1 : -(η⁻¹) * lapB (sb n) (fun z => r z t) x = lapB (sb n) (potV η r t) x := hlap.symm
  have : η⁻¹ * (mx δ y x * (δ⁻¹ * (potV η r t x - W))) * lapB (sb n) (fun z => r z t) x =
      -(mx δ y x * (δ⁻¹ * (potV η r t x - W))) * lapB (sb n) (potV η r t) x := by
    rw [← hF1]; ring
  have hF1x : F δ 1 x y t = mx δ y x * (δ⁻¹ * (potV η r t x - W)) := congrFun (h1 t) x
  rw [hF1x, this]
  ring

private lemma lapB_aff {p q : Space n → ℝ} (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) (a c : ℝ)
    (x : Space n) :
    lapB (sb n) (fun z => a * (p z + q z + c)) x = a * (lapB (sb n) p x + lapB (sb n) q x) := by
  have e : (fun z => a * (p z + q z + c)) =
      fun z => a * ((fun z => p z + q z) z + (fun _ => c) z) := rfl
  rw [e, lapB_const_mul _ ((hp.add hq).add contDiff_const),
    lapB_add (hp.add hq) contDiff_const, lapB_add hp hq, lapB_const, add_zero]

private lemma fderiv_aff_apply {p q : Space n → ℝ} (hp : Differentiable ℝ p)
    (hq : Differentiable ℝ q)
    (a c : ℝ) (x v : Space n) :
    fderiv ℝ (fun z => a * (p z + q z + c)) x v = a * (fderiv ℝ p x v + fderiv ℝ q x v) := by
  have h : HasFDerivAt (fun z => a * (p z + q z + c)) (a • (fderiv ℝ p x + fderiv ℝ q x)) x :=
    (((hp x).hasFDerivAt.add (hq x).hasFDerivAt).add_const c).const_mul a
  rw [h.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]

private lemma lapB_halfsq_sub {V : Space n → ℝ} (hV : ContDiff ℝ 2 V) (W : ℝ) (x : Space n) :
    lapB (sb n) (fun z => V z ^ 2 / 2 - W * V z) x =
      V x * lapB (sb n) V x + gradSq V x - W * lapB (sb n) V x := by
  have e : (fun z => V z ^ 2 / 2 - W * V z) =
      fun z => (fun z => (1 / 2 : ℝ) * (V z * V z)) z + (fun z => (-W) * V z) z := by
    ext z; ring
  rw [e, lapB_add (contDiff_const.mul (hV.mul hV)) (contDiff_const.mul hV),
    lapB_const_mul _ (hV.mul hV), lapB_const_mul _ hV, lapB_mul hV hV]
  unfold gradSq
  simp only [sq]
  ring

private lemma fderiv_halfsq_sub {V : Space n → ℝ} (hV : Differentiable ℝ V) (W : ℝ)
    (x v : Space n) :
    fderiv ℝ (fun z => V z ^ 2 / 2 - W * V z) x v =
      V x * fderiv ℝ V x v - W * fderiv ℝ V x v := by
  have h1 := ((hV x).hasFDerivAt.mul (hV x).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have h2 := (hV x).hasFDerivAt.const_mul W
  have h : HasFDerivAt (fun z => V z ^ 2 / 2 - W * V z)
      ((1 / 2 : ℝ) • (V x • fderiv ℝ V x + V x • fderiv ℝ V x) - W • fderiv ℝ V x) x := by
    convert h1.sub h2 using 1
    ext z; simp only [Pi.sub_apply, Pi.mul_apply]; ring
  rw [h.fderiv]
  simp only [sub_apply, smul_apply,
    add_apply, smul_eq_mul]
  ring

/-- The candidate solves the second-order tether equation. -/
private lemma ou_coeffTwo {η : ℝ} {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) {δ : ℝ} (hδ : 0 < δ)
    (y : Space n) (t : ℝ) (x : Space n) :
    δ * lapB (sb n) (coeffTwo η r δ y t) x - fderiv ℝ (coeffTwo η r δ y t) x (x - y) =
      δ⁻¹ * (potU η r t x - heat δ (potU η r t) y) + δ⁻¹ * gradSq (potV η r t) x +
        δ⁻¹ * (potV η r t x - heat δ (potV η r t) y) *
          (lapB (sb n) (potV η r t) x - δ⁻¹ * fderiv ℝ (potV η r t) x (x - y)) := by
  set V := potV η r t
  set U := potU η r t
  set W := heat δ V y
  have hV := hr.potV η t
  have hU := hr.potU η t
  have hV2 : ContDiff ℝ 2 V := contDiff_infty.1 hV.1 2
  have hp : ContDiff ℝ 2 fun z => V z ^ 2 / 2 - W * V z :=
    ((hV2.pow 2).div_const 2).sub (contDiff_const.mul hV2)
  have hP := contDiff_mehlerP (y := y) hU hδ
  have e : coeffTwo η r δ y t = fun z => (δ ^ 2)⁻¹ * ((fun z => V z ^ 2 / 2 - W * V z) z +
      mehlerP U δ y z + (W ^ 2 - heat δ (fun z => V z ^ 2) y / 2)) := rfl
  rw [e, lapB_aff hp hP, fderiv_aff_apply (hp.differentiable (by norm_num))
    (hP.differentiable (by norm_num)), lapB_halfsq_sub hV2, fderiv_halfsq_sub hV.differentiable]
  have hou := mehlerP_ou (y := y) hU hδ x
  have hD : fderiv ℝ (mehlerP U δ y) x (x - y) =
      δ * lapB (sb n) (mehlerP U δ y) x - δ * (U x - heat δ U y) := by linarith
  rw [hD]
  field_simp
  ring

/-- Bounds for `a (p + q + c)`. -/
private lemma aff_bounds {p q : Space n → ℝ} (y : Space n) (hp : ContDiff ℝ 2 p)
    (hq : ContDiff ℝ 2 q)
    (a c : ℝ) {Kp Kq : ℝ} (hp0 : ∀ z, ‖p z‖ ≤ Kp * (1 + ‖z - y‖)) (hp1 : ∀ z, ‖fderiv ℝ p z‖ ≤ Kp)
    (hp2 : ∀ z, ‖fderiv ℝ (fderiv ℝ p) z‖ ≤ Kp) (hq0 : ∀ z, ‖q z‖ ≤ Kq * (1 + ‖z - y‖))
    (hq1 : ∀ z, ‖fderiv ℝ q z‖ ≤ Kq) (hq2 : ∀ z, ‖fderiv ℝ (fderiv ℝ q) z‖ ≤ Kq) :
    ∃ K, (∀ z, ‖a * (p z + q z + c)‖ ≤ K * (1 + ‖z - y‖)) ∧
      (∀ z, ‖fderiv ℝ (fun z => a * (p z + q z + c)) z‖ ≤ K) ∧
      ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => a * (p z + q z + c))) z‖ ≤ K := by
  have hKp : 0 ≤ Kp := (norm_nonneg _).trans (hp1 0)
  have hKq : 0 ≤ Kq := (norm_nonneg _).trans (hq1 0)
  have hpd := hp.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hqd := hq.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hg : ContDiff ℝ 2 fun z => a * (p z + q z + c) := contDiff_const.mul
      ((hp.add hq).add contDiff_const)
  refine ⟨|a| * (Kp + Kq + |c|), fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have h1 := hp0 z
    have h2 := hq0 z
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [Real.norm_eq_abs] at h1 h2
    have hr0 : 0 ≤ ‖z - y‖ := norm_nonneg _
    have : |p z + q z + c| ≤ (Kp + Kq + |c|) * (1 + ‖z - y‖) := by
      calc |p z + q z + c| ≤ |p z| + |q z| + |c| := abs_add_three _ _ _
        _ ≤ Kp * (1 + ‖z - y‖) + Kq * (1 + ‖z - y‖) + |c| * (1 + ‖z - y‖) := by
          gcongr; nlinarith [abs_nonneg c]
        _ = _ := by ring
    calc |a| * |p z + q z + c| ≤ |a| * ((Kp + Kq + |c|) * (1 + ‖z - y‖)) := by gcongr
      _ = _ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_aff_apply hpd hqd, Real.norm_eq_abs, abs_mul]
    have h1 := (fderiv ℝ p z).le_opNorm v
    have h2 := (fderiv ℝ q z).le_opNorm v
    rw [Real.norm_eq_abs] at h1 h2
    have : |fderiv ℝ p z v + fderiv ℝ q z v| ≤ (Kp + Kq + |c|) * ‖v‖ := by
      calc _ ≤ |fderiv ℝ p z v| + |fderiv ℝ q z v| := abs_add_le _ _
        _ ≤ Kp * ‖v‖ + Kq * ‖v‖ + |c| * ‖v‖ := by
          have := mul_le_mul_of_nonneg_right (hp1 z) (norm_nonneg v)
          have := mul_le_mul_of_nonneg_right (hq1 z) (norm_nonneg v)
          nlinarith [abs_nonneg c, norm_nonneg v, mul_nonneg (abs_nonneg c) (norm_nonneg v)]
        _ = _ := by ring
    calc |a| * |fderiv ℝ p z v + fderiv ℝ q z v| ≤ |a| * ((Kp + Kq + |c|) * ‖v‖) := by gcongr
      _ = _ := by ring
  · refine norm_fderiv_fderiv_le_of_dir hg (by positivity) (fun z v w => ?_) z
    have e : (fun z => fderiv ℝ (fun z => a * (p z + q z + c)) z w) =
        fun z => a * ((fun z => fderiv ℝ p z w) z + (fun z => fderiv ℝ q z w) z + 0) := by
      ext z; rw [fderiv_aff_apply hpd hqd, add_zero]
    rw [e, fderiv_aff_apply (differentiable_dir hp w) (differentiable_dir hq w), abs_mul]
    have h1 := abs_dir_dir_le hp hp2 z v w
    have h2 := abs_dir_dir_le hq hq2 z v w
    have : |fderiv ℝ (fun z => fderiv ℝ p z w) z v + fderiv ℝ (fun z => fderiv ℝ q z w) z v| ≤
        (Kp + Kq + |c|) * ‖v‖ * ‖w‖ := by
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ Kp * ‖v‖ * ‖w‖ + Kq * ‖v‖ * ‖w‖ + |c| * ‖v‖ * ‖w‖ := by
          have : 0 ≤ |c| * ‖v‖ * ‖w‖ := by positivity
          linarith
        _ = _ := by ring
    calc |a| * _ ≤ |a| * ((Kp + Kq + |c|) * ‖v‖ * ‖w‖) := by gcongr
      _ = _ := by ring

private lemma integral_mx_mul_coeffTwo {η : ℝ} {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) {δ : ℝ}
    (hδ : 0 < δ) (y : Space n) (t : ℝ) :
    ∫ x, mx δ y x * coeffTwo η r δ y t x = 0 := by
  set V := potV η r t
  set U := potU η r t
  set W := heat δ V y
  have hV := hr.potV η t
  have hU := hr.potU η t
  obtain ⟨CV, hCV⟩ := hV.bound
  have hpc : Continuous fun z => V z ^ 2 / 2 - W * V z := by
    have := hV.continuous; fun_prop
  obtain ⟨Cp, hCp⟩ := ((((hV.mul hV).const_mul (1 / 2)).add (hV.const_mul (-W)))).bound
  have hpb : ∀ z, ‖V z ^ 2 / 2 - W * V z‖ ≤ Cp := fun z => by
    have := hCp z; convert this using 2; ring
  -- `P` is continuous and of linear growth
  obtain ⟨C₁, hC₁⟩ := hU.fderiv_bound
  obtain ⟨K, hK⟩ := (bddSmooth_lapB hU).bound
  have hK' : ∀ z, |lapB (sb n) U z| ≤ K := fun z => by rw [← Real.norm_eq_abs]; exact hK z
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hPc : Continuous (mehlerP U δ y) := (contDiff_mehlerP hU hδ).continuous
  have hPint : Integrable fun x => mx δ y x * mehlerP U δ y x := by
    refine (((integrable_mx_mul_one_add hδ y).const_mul (δ * (C₁ + K / 2 * δ)))).mono'
      ((contDiff_mx hδ y).continuous.mul hPc).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (mx_pos hδ y x).le, Real.norm_eq_abs]
    have h := abs_mehlerP_le (y := y) hU hδ hC₁ hK' x
    have hm := mx_pos hδ y x
    have : δ * (C₁ * ‖x - y‖ + K / 2 * δ) ≤ δ * (C₁ + K / 2 * δ) * (1 + ‖x - y‖) := by
      have : 0 ≤ K / 2 * δ := by positivity
      nlinarith [norm_nonneg (x - y), mul_nonneg hδ.le hC₁0, mul_nonneg hδ.le this]
    calc mx δ y x * |mehlerP U δ y x| ≤ mx δ y x * (δ * (C₁ + K / 2 * δ) * (1 + ‖x - y‖)) := by
          gcongr; exact h.trans this
      _ = _ := by ring
  have e : (fun x => mx δ y x * coeffTwo η r δ y t x) = fun x =>
      (δ ^ 2)⁻¹ * (mx δ y x * (V x ^ 2 / 2 - W * V x)) + (δ ^ 2)⁻¹ *
        (mx δ y x * mehlerP U δ y x) +
        (δ ^ 2)⁻¹ * (W ^ 2 - heat δ (fun z => V z ^ 2) y / 2) * mx δ y x := by
    ext x; unfold coeffTwo; ring
  have i1 : Integrable fun x => (δ ^ 2)⁻¹ * (mx δ y x * (V x ^ 2 / 2 - W * V x)) :=
    (integrable_mx_mul hδ y hpc hpb).const_mul _
  have i2 : Integrable fun x => (δ ^ 2)⁻¹ * (mx δ y x * mehlerP U δ y x) := hPint.const_mul _
  have i12 : Integrable fun x => (δ ^ 2)⁻¹ * (mx δ y x * (V x ^ 2 / 2 - W * V x)) +
      (δ ^ 2)⁻¹ * (mx δ y x * mehlerP U δ y x) := i1.add i2
  rw [e, integral_add i12 ((integrable_mx hδ y).const_mul _), integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_mx_mul hδ y hpc,
    integral_mx_mul_mehlerP hU hδ, integral_mx hδ]
  -- `heat δ (V²/2 - W V) y = heat δ (V²) y / 2 - W²`
  have hh : heat δ (fun z => V z ^ 2 / 2 - W * V z) y = heat δ
      (fun z => V z ^ 2) y / 2 - W * W := by
    unfold heat
    have hi1 : Integrable (fun w => V (y + Real.sqrt δ • w) ^ 2) (ProbabilityTheory.stdGaussian
        (Space n)) :=
      integrable_heat_integrand (f := fun z => V z ^ 2) (C := CV ^ 2) (hV.continuous.pow 2)
        (fun z => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs _).symm.le.trans (hCV z)) 2) δ y
    have hi2 := integrable_heat_integrand hV.continuous hCV δ y
    rw [integral_sub (hi1.div_const 2) (hi2.const_mul W), integral_div, integral_const_mul]
    rfl
  rw [hh]
  ring

/-- **The second-order coefficient** (derived here; the source does not give `f₂` in closed form):
`f₂ = M_δ(x - y) g₂(x)` with the explicit `g₂` built from `V = -r/η`, its Gaussian averages and
the Mehler solution for `U = ∂ₜV`. -/
private theorem coeff_two_eq {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ}
    (hr : BoundedSmooth r) (hcoeff : IsCoefficientHierarchy η r F) {δ : ℝ} (hδ : 0 < δ)
    (y : Space n) (t : ℝ) :
    (fun x => F δ 2 x y t) = fun x => mx δ y x * coeffTwo η r δ y t x := by
  obtain ⟨hsm, hsx, -, hint, hpde⟩ := hcoeff δ hδ
  set V := potV η r t
  set U := potU η r t
  set W := heat δ V y
  have hV := hr.potV η t
  have hU := hr.potU η t
  have hV2 : ContDiff ℝ 2 V := contDiff_infty.1 hV.1 2
  have hp : ContDiff ℝ 2 fun z => V z ^ 2 / 2 - W * V z :=
    ((hV2.pow 2).div_const 2).sub (contDiff_const.mul hV2)
  have hP := contDiff_mehlerP (y := y) hU hδ
  have hg2 : ContDiff ℝ 2 (coeffTwo η r δ y t) := contDiff_const.mul
      ((hp.add hP).add contDiff_const)
  have ha : ContDiff ℝ 2 fun z => F δ 2 z y t := contDiff_infty.1 (contDiff_slice (hsm 2) y t) 2
  have hm : ContDiff ℝ 2 (mx δ y) := contDiff_infty.1 (contDiff_mx hδ y) 2
  have hb : ContDiff ℝ 2 fun z => mx δ y z * coeffTwo η r δ y t z := hm.mul hg2
  obtain ⟨φ, hφ⟩ := hsx 2 y t
  have hφ' : (fun z => F δ 2 z y t) = ⇑φ := funext fun z => (hφ z).symm
  obtain ⟨Ca, hda⟩ := schwartz_decay φ
  -- bounds for the candidate
  have hpB : BddSmooth fun z => V z ^ 2 / 2 - W * V z := by
    have : (fun z => V z ^ 2 / 2 - W * V z) = fun z => (1 / 2) * (V z * V z) + (-W) * V z := by
      ext z; ring
    rw [this]; exact ((hV.mul hV).const_mul _).add (hV.const_mul _)
  obtain ⟨Kp, hKp0, hKp1, hKp2⟩ := BddSmooth.decay_bounds hpB y
  obtain ⟨C₁, hC₁⟩ := hU.fderiv_bound
  obtain ⟨C₂, hC₂⟩ := hU.fderiv2_bound
  obtain ⟨K, hK⟩ := (bddSmooth_lapB hU).bound
  have hK' : ∀ z, |lapB (sb n) U z| ≤ K := fun z => by rw [← Real.norm_eq_abs]; exact hK z
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hC₂ 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set Kq := δ * (C₁ + K / 2 * δ) + δ * C₁ + δ * C₂
  have hq0 : ∀ z, ‖mehlerP U δ y z‖ ≤ Kq * (1 + ‖z - y‖) := fun z => by
    rw [Real.norm_eq_abs]
    refine (abs_mehlerP_le hU hδ hC₁ hK' z).trans ?_
    have hA : 0 ≤ δ * (C₁ + K / 2 * δ) := by positivity
    have hB : 0 ≤ δ * C₁ + δ * C₂ := by positivity
    have hr0 : 0 ≤ ‖z - y‖ := norm_nonneg _
    have h1 : δ * (C₁ * ‖z - y‖ + K / 2 * δ) ≤ δ * (C₁ + K / 2 * δ) * (1 + ‖z - y‖) := by
      have : δ * (C₁ + K / 2 * δ) * (1 + ‖z - y‖) - δ * (C₁ * ‖z - y‖ + K / 2 * δ) =
          δ * C₁ + δ * (K / 2 * δ) * ‖z - y‖ := by ring
      have : 0 ≤ δ * (K / 2 * δ) * ‖z - y‖ := by positivity
      have : 0 ≤ δ * C₁ := by positivity
      linarith
    have h2 : δ * (C₁ + K / 2 * δ) * (1 + ‖z - y‖) ≤ Kq * (1 + ‖z - y‖) := by
      gcongr; simp only [Kq]; linarith
    exact h1.trans h2
  have hq1 : ∀ z, ‖fderiv ℝ (mehlerP U δ y) z‖ ≤ Kq := fun z => by
    refine (norm_fderiv_mehlerP_le hU hδ hC₁ z).trans ?_
    have hA : 0 ≤ δ * (C₁ + K / 2 * δ) := by positivity
    have : 0 ≤ δ * C₂ := by positivity
    simp only [Kq]; linarith
  have hq2 : ∀ z, ‖fderiv ℝ (fderiv ℝ (mehlerP U δ y)) z‖ ≤ Kq := fun z => by
    refine (norm_fderiv2_mehlerP_le hU hδ hC₂ z).trans ?_
    have hA : 0 ≤ δ * (C₁ + K / 2 * δ) := by positivity
    have : 0 ≤ δ * C₁ := by positivity
    simp only [Kq]; linarith
  obtain ⟨Kg, hKg0, hKg1, hKg2⟩ := aff_bounds y hp hP (δ ^ 2)⁻¹
    (W ^ 2 - heat δ (fun z => V z ^ 2) y / 2) hKp0 hKp1 hKp2 hq0 hq1 hq2
  obtain ⟨Cb, hdb⟩ := decay_mx_mul hδ y hg2 (K := Kg) hKg0 hKg1 hKg2
  refine eq_of_ou (δ := δ) y ha hb (Ca := Ca) (Cb := Cb)
    (fun x => by rw [hφ']; simpa only [hφ] using hda x) hdb (fun x => ?_) ?_
  · rw [← tetherOperator_eq ha x, (hpde x y t).2.2, transport_coeff_one hr hcoeff hδ y t x,
      ouOp_mx_mul hδ y hg2 x, ou_coeffTwo hr hδ y t x]
  · rw [hint 2 y t, integral_mx_mul_coeffTwo hr hδ y t]
    simp

/-! ### Integrals over the anchors -/

private lemma mx_symm (δ : ℝ) (x y : Space n) : mx δ y x = mx δ x y := by
  unfold mx maxwellian
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [ProbabilityTheory.gaussianPDFReal, PiLp.sub_apply]
  congr 3
  ring

private lemma integral_mx_anchor {δ : ℝ} (hδ : 0 < δ) (x : Space n) : ∫ y, mx δ y x = 1 := by
  simp_rw [mx_symm δ x]; exact integral_mx hδ x

private lemma integrable_mx_anchor {δ : ℝ} (hδ : 0 < δ)
    (x : Space n) : Integrable fun y => mx δ y x := by
  simp_rw [mx_symm δ x]; exact integrable_mx hδ x

private lemma integrable_mx_anchor_mul {δ : ℝ} (hδ : 0 < δ) (x : Space n) {k : Space n → ℝ}
    (hk : Continuous k) {C : ℝ} (hC : ∀ z, ‖k z‖ ≤ C) : Integrable fun y => mx δ y x * k y :=
  (integrable_mx_anchor hδ x).mul_bdd hk.aestronglyMeasurable (ae_of_all _ hC)

private lemma integrable_mx_anchor_one_add {δ : ℝ} (hδ : 0 < δ) (x : Space n) :
    Integrable fun y => mx δ y x * (1 + ‖x - y‖) := by
  have e : (fun y => mx δ y x * (1 + ‖x - y‖)) = fun y => mx δ x y * (1 + ‖y - x‖) := by
    ext y; rw [mx_symm, norm_sub_rev]
  rw [e]; exact integrable_mx_mul_one_add hδ x

/-- The anchor integral of the Mehler term. -/
private lemma integral_mx_mehlerP_anchor {U : Space n → ℝ} (hU : BddSmooth U) {δ : ℝ} (hδ : 0 < δ)
    (x : Space n) :
    ∫ y, mx δ y x * mehlerP U δ y x =
      -δ * ∫ θ in Set.Ioc (0 : ℝ) 1, θ⁻¹ * (heat (2 * δ * (1 - θ)) U x - heat (2 * δ) U x) := by
  obtain ⟨C₀, hC₀⟩ := hU.bound
  obtain ⟨C₁, hC₁⟩ := hU.fderiv_bound
  obtain ⟨K, hK⟩ := (bddSmooth_lapB hU).bound
  have hK' : ∀ z, |lapB (sb n) U z| ≤ K := fun z => by rw [← Real.norm_eq_abs]; exact hK z
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have e1 : (fun y => mx δ y x * mehlerP U δ y x) =
      fun y => -δ * ∫ θ in Set.Ioc (0 : ℝ) 1, mx δ y x * mehlerΨ U δ y θ x := by
    ext y; unfold mehlerP; rw [integral_const_mul]; ring
  rw [e1, integral_const_mul]
  congr 1
  have hswap := integral_swap_Ioc (G := fun y θ => mx δ y x * mehlerΨ U δ y θ x)
    (w := fun y => (C₁ + K / 2 * δ) * (mx δ y x * (1 + ‖x - y‖))) ?_
    ((integrable_mx_anchor_one_add hδ x).const_mul _) ?_
  · rw [hswap]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
    simp only
    have hc : Continuous fun y => heat (mvar δ θ) U (mpt y x θ) :=
      (continuous_heat hU.continuous hC₀).comp (f := fun y => (mvar δ θ, mpt y x θ))
        (by unfold mpt; fun_prop)
    have hc2 : Continuous fun y => heat δ U y :=
      (continuous_heat hU.continuous hC₀).comp (f := fun y => (δ, y)) (by fun_prop)
    have e2 : (fun y => mx δ y x * mehlerΨ U δ y θ x) = fun y =>
        θ⁻¹ * (mx δ y x * heat (mvar δ θ) U (mpt y x θ)) - θ⁻¹ * (mx δ y x * heat δ U y) := by
      ext y; unfold mehlerΨ; ring
    rw [e2, integral_sub ((integrable_mx_anchor_mul hδ x hc (C := C₀) fun z =>
        norm_heat_le hC₀ _ _).const_mul _) ((integrable_mx_anchor_mul hδ x hc2 (C := C₀) fun z =>
        norm_heat_le hC₀ _ _).const_mul _),
      integral_const_mul, integral_const_mul, integral_mx_mul_anchor hδ x hc,
      integral_mx_mul_anchor hδ x hc2, heat_heat hU.continuous hC₀ hδ.le hδ.le]
    have h3 : heat δ (fun y => heat (mvar δ θ) U (mpt y x θ)) x = heat (2 * δ * (1 - θ)) U x := by
      unfold heat
      have := integral_heat_affine (V := Space n) hU.continuous hC₀ (mvar_nonneg hδ hθ) x
        ((1 - θ) * Real.sqrt δ)
      rw [show ((1 - θ) * Real.sqrt δ) ^ 2 + mvar δ θ = 2 * δ * (1 - θ) by
        rw [mul_pow, Real.sq_sqrt hδ.le]; unfold mvar; ring] at this
      unfold heat at this
      rw [← this]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [mpt]
      congr 1
      ext w1
      congr 1
      module
    rw [h3, show δ + δ = 2 * δ by ring]
    ring
  · refine ContinuousOn.mul ((contDiff_mx hδ x).continuous.comp continuous_fst |>.continuousOn
      |>.congr fun p _ => mx_symm δ x p.1) ?_
    have hc := (continuous_heat hU.continuous hC₀).comp
      (f := fun p : Space n × ℝ => (mvar δ p.2, mpt p.1 x p.2)) (by unfold mvar mpt; fun_prop)
    have hc2 := (continuous_heat hU.continuous hC₀).comp
      (f := fun p : Space n × ℝ => (δ, p.1)) (by fun_prop)
    refine ((hc.sub hc2).continuousOn).div continuous_snd.continuousOn ?_
    rintro ⟨y, θ⟩ ⟨-, hθ⟩
    exact hθ.1.ne'
  · intro y θ hθ
    rw [abs_mul, abs_of_pos (mx_pos hδ y x)]
    have hΨ := abs_mehlerΨ_le (y := y) hU hδ hC₁ hK' hθ x
    have hm := mx_pos hδ y x
    calc mx δ y x * |mehlerΨ U δ y θ x| ≤ mx δ y x * (C₁ * ‖x - y‖ + K / 2 * δ) := by gcongr
      _ ≤ (C₁ + K / 2 * δ) * (mx δ y x * (1 + ‖x - y‖)) := by
        have ha : 0 ≤ K / 2 * δ := by positivity
        have h1 : 0 ≤ mx δ y x * C₁ := mul_nonneg hm.le hC₁0
        have h2 : 0 ≤ mx δ y x * (K / 2 * δ) * ‖x - y‖ :=
          mul_nonneg (mul_nonneg hm.le ha) (norm_nonneg _)
        nlinarith

/-- The quadratic part of `∫ f₂ dy`, times `δ²`. -/
private noncomputable def sTerm (η : ℝ) (r : Space n → ℝ → ℝ) (δ t : ℝ) (x : Space n) : ℝ :=
  potV η r t x ^ 2 / 2 - potV η r t x * heat (2 * δ) (potV η r t) x +
    heat δ (fun y => heat δ (potV η r t) y ^ 2) x -
    heat (2 * δ) (fun z => potV η r t z ^ 2) x / 2

/-- The Mehler part of `∫ f₂ dy`, times `δ²`. -/
private noncomputable def ptTerm (η : ℝ) (r : Space n → ℝ → ℝ) (δ t : ℝ) (x : Space n) : ℝ :=
  -δ * ∫ θ in Set.Ioc (0 : ℝ) 1,
    θ⁻¹ * (heat (2 * δ * (1 - θ)) (potU η r t) x - heat (2 * δ) (potU η r t) x)

private lemma integral_coeff_zero {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ} (hcoeff : IsCoefficientHierarchy η r F)
    {δ : ℝ} (hδ : 0 < δ) (x : Space n) (t : ℝ) : ∫ y, F δ 0 x y t = 1 := by
  have e : (fun y => F δ 0 x y t) = fun y => mx δ y x :=
    funext fun y => congrFun (coeff_zero_eq hcoeff hδ y t) x
  rw [e, integral_mx_anchor hδ]

private lemma integral_coeff_one {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ} (hr : BoundedSmooth r)
    (hcoeff : IsCoefficientHierarchy η r F) {δ : ℝ} (hδ : 0 < δ) (x : Space n) (t : ℝ) :
    ∫ y, F δ 1 x y t = δ⁻¹ * (potV η r t x - heat (2 * δ) (potV η r t) x) := by
  have hV := hr.potV η t
  obtain ⟨C, hC⟩ := hV.bound
  have hW : Continuous fun y => heat δ (potV η r t) y :=
    (continuous_heat hV.continuous hC).comp (f := fun y => (δ, y)) (by fun_prop)
  have e : (fun y => F δ 1 x y t) = fun y =>
      δ⁻¹ * potV η r t x * mx δ y x - δ⁻¹ * (mx δ y x * heat δ (potV η r t) y) := by
    ext y; rw [congrFun (coeff_one_eq hr hcoeff hδ y t) x]; unfold potV; ring
  rw [e, integral_sub ((integrable_mx_anchor hδ x).const_mul _)
      ((integrable_mx_anchor_mul hδ x hW (C := C) fun z => norm_heat_le hC _ _).const_mul _),
    integral_const_mul, integral_const_mul, integral_mx_anchor hδ, integral_mx_mul_anchor hδ x hW,
    heat_heat hV.continuous hC hδ.le hδ.le, show δ + δ = 2 * δ by ring]
  ring

private lemma integral_coeff_two {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ} (hr : BoundedSmooth r)
    (hcoeff : IsCoefficientHierarchy η r F) {δ : ℝ} (hδ : 0 < δ) (x : Space n) (t : ℝ) :
    ∫ y, F δ 2 x y t = (δ ^ 2)⁻¹ * (sTerm η r δ t x + ptTerm η r δ t x) := by
  set V := potV η r t
  set U := potU η r t
  have hV := hr.potV η t
  have hU := hr.potU η t
  obtain ⟨C, hC⟩ := hV.bound
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hV2b : ∀ z, ‖V z ^ 2‖ ≤ C ^ 2 := fun z => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hC z) 2
  have hW : Continuous fun y => heat δ V y :=
    (continuous_heat hV.continuous hC).comp (f := fun y => (δ, y)) (by fun_prop)
  have hWb : ∀ y, ‖heat δ V y‖ ≤ C := fun y => norm_heat_le hC _ _
  have hW2 : Continuous fun y => heat δ V y ^ 2 := hW.pow 2
  have hW2b : ∀ y, ‖heat δ V y ^ 2‖ ≤ C ^ 2 := fun y => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hWb y) 2
  have hH : Continuous fun y => heat δ (fun z => V z ^ 2) y :=
    (continuous_heat (hV.continuous.pow 2) hV2b).comp (f := fun y => (δ, y)) (by fun_prop)
  have hHb : ∀ y, ‖heat δ (fun z => V z ^ 2) y‖ ≤ C ^ 2 := fun y => norm_heat_le hV2b _ _
  -- the Mehler term is integrable in the anchor
  obtain ⟨C₁, hC₁⟩ := hU.fderiv_bound
  obtain ⟨K, hK⟩ := (bddSmooth_lapB hU).bound
  have hK' : ∀ z, |lapB (sb n) U z| ≤ K := fun z => by rw [← Real.norm_eq_abs]; exact hK z
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hPint : Integrable fun y => mx δ y x * mehlerP U δ y x := by
    refine ((integrable_mx_anchor_one_add hδ x).const_mul (δ * (C₁ + K / 2 * δ))).mono' ?_
      (ae_of_all _ fun y => ?_)
    · -- measurability: `P_y(x)` is the limit of continuous functions of `y`; use the swap form
      have e1 : (fun y => mx δ y x * mehlerP U δ y x) =
          fun y => -δ * ∫ θ in Set.Ioc (0 : ℝ) 1, mx δ y x * mehlerΨ U δ y θ x := by
        ext y; unfold mehlerP; rw [integral_const_mul]; ring
      rw [e1]
      refine (aestronglyMeasurable_integral_Ioc ?_).const_mul _
      obtain ⟨C₀, hC₀⟩ := hU.bound
      refine ContinuousOn.mul ((contDiff_mx hδ x).continuous.comp continuous_fst |>.continuousOn
        |>.congr fun p _ => mx_symm δ x p.1) ?_
      have hc := (continuous_heat hU.continuous hC₀).comp
        (f := fun p : Space n × ℝ => (mvar δ p.2, mpt p.1 x p.2)) (by unfold mvar mpt; fun_prop)
      have hc2 := (continuous_heat hU.continuous hC₀).comp
        (f := fun p : Space n × ℝ => (δ, p.1)) (by fun_prop)
      refine ((hc.sub hc2).continuousOn).div continuous_snd.continuousOn ?_
      rintro ⟨y, θ⟩ ⟨-, hθ⟩
      exact hθ.1.ne'
    · rw [norm_mul, Real.norm_of_nonneg (mx_pos hδ y x).le, Real.norm_eq_abs]
      have h := abs_mehlerP_le (y := y) hU hδ hC₁ hK' x
      have hm := mx_pos hδ y x
      have : δ * (C₁ * ‖x - y‖ + K / 2 * δ) ≤ δ * (C₁ + K / 2 * δ) * (1 + ‖x - y‖) := by
        have ha : 0 ≤ K / 2 * δ := by positivity
        have : δ * (C₁ + K / 2 * δ) * (1 + ‖x - y‖) - δ * (C₁ * ‖x - y‖ + K / 2 * δ) =
            δ * C₁ + δ * (K / 2 * δ) * ‖x - y‖ := by ring
        have : 0 ≤ δ * (K / 2 * δ) * ‖x - y‖ := by positivity
        have : 0 ≤ δ * C₁ := by positivity
        linarith
      calc mx δ y x * |mehlerP U δ y x| ≤ mx δ y x * (δ * (C₁ + K / 2 * δ) * (1 + ‖x - y‖)) := by
            gcongr; exact h.trans this
        _ = _ := by ring
  have e : (fun y => F δ 2 x y t) = fun y =>
      (δ ^ 2)⁻¹ * (V x ^ 2 / 2) * mx δ y x - (δ ^ 2)⁻¹ * V x * (mx δ y x * heat δ V y) +
        (δ ^ 2)⁻¹ * (mx δ y x * mehlerP U δ y x) + (δ ^ 2)⁻¹ * (mx δ y x * heat δ V y ^ 2) -
        (δ ^ 2)⁻¹ / 2 * (mx δ y x * heat δ (fun z => V z ^ 2) y) := by
    ext y; rw [congrFun (coeff_two_eq hr hcoeff hδ y t) x]; unfold coeffTwo; ring
  have i1 : Integrable fun y => (δ ^ 2)⁻¹ * (V x ^ 2 / 2) * mx δ y x :=
    (integrable_mx_anchor hδ x).const_mul _
  have i2 : Integrable fun y => (δ ^ 2)⁻¹ * V x * (mx δ y x * heat δ V y) :=
    (integrable_mx_anchor_mul hδ x hW hWb).const_mul _
  have i3 : Integrable fun y => (δ ^ 2)⁻¹ * (mx δ y x * mehlerP U δ y x) := hPint.const_mul _
  have i4 : Integrable fun y => (δ ^ 2)⁻¹ * (mx δ y x * heat δ V y ^ 2) :=
    (integrable_mx_anchor_mul hδ x hW2 hW2b).const_mul _
  have i5 : Integrable fun y => (δ ^ 2)⁻¹ / 2 * (mx δ y x * heat δ (fun z => V z ^ 2) y) :=
    (integrable_mx_anchor_mul hδ x hH hHb).const_mul _
  have i12 : Integrable fun y => (δ ^ 2)⁻¹ * (V x ^ 2 / 2) * mx δ y x -
      (δ ^ 2)⁻¹ * V x * (mx δ y x * heat δ V y) := i1.sub i2
  have i123 : Integrable fun y => (δ ^ 2)⁻¹ * (V x ^ 2 / 2) * mx δ y x -
      (δ ^ 2)⁻¹ * V x * (mx δ y x * heat δ V y) +
      (δ ^ 2)⁻¹ * (mx δ y x * mehlerP U δ y x) := i12.add i3
  have i1234 : Integrable fun y => (δ ^ 2)⁻¹ * (V x ^ 2 / 2) * mx δ y x -
      (δ ^ 2)⁻¹ * V x * (mx δ y x * heat δ V y) +
      (δ ^ 2)⁻¹ * (mx δ y x * mehlerP U δ y x) + (δ ^ 2)⁻¹ * (mx δ y x * heat δ V y ^ 2) :=
    i123.add i4
  rw [e, integral_sub i1234 i5, integral_add i123 i4, integral_add i12 i3, integral_sub i1 i2]
  simp only [integral_const_mul]
  rw [integral_mx_anchor hδ, integral_mx_mul_anchor hδ x hW, integral_mx_mul_anchor hδ x hW2,
    integral_mx_mul_anchor hδ x hH, integral_mx_mehlerP_anchor hU hδ x,
    heat_heat hV.continuous hC hδ.le hδ.le,
    heat_heat (f := fun z => V z ^ 2) (hV.continuous.pow 2) hV2b hδ.le hδ.le,
    show δ + δ = 2 * δ by ring]
  unfold sTerm ptTerm
  ring

/-! ### Asymptotics of the anchor integrals -/

/-- The Mehler part: `ptTerm = δ² ΔU + O(δ³)`. -/
private lemma abs_ptTerm_sub_le {η : ℝ} {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (t : ℝ) {K : ℝ}
    (hK : ∀ z, |lapB (sb n) (lapB (sb n) (potU η r t)) z| ≤ K) {δ : ℝ} (hδ : 0 < δ)
    (x : Space n) :
    |ptTerm η r δ t x - δ ^ 2 * lapB (sb n) (potU η r t) x| ≤ K * δ ^ 3 := by
  set U := potU η r t
  have hU := hr.potU η t
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  obtain ⟨C₀, hC₀⟩ := hU.bound
  set g : ℝ → ℝ := fun θ => θ⁻¹ * (heat (2 * δ * (1 - θ)) U x - heat (2 * δ) U x)
  have hgb : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, |g θ - -(δ * lapB (sb n) U x)| ≤ K * δ ^ 2 := by
    intro θ hθ
    have h := abs_heat_sub_heat_sub_le_B hU hK (a := 2 * δ) (c := 2 * δ * (1 - θ))
      (by nlinarith [hθ.2]) (by nlinarith [hθ.1]) x
    have e : g θ - -(δ * lapB (sb n) U x) =
        -θ⁻¹ * (heat (2 * δ) U x - heat (2 * δ * (1 - θ)) U x -
          (2 * δ - 2 * δ * (1 - θ)) / 2 * lapB (sb n) U x) := by
      have hθ0 : θ ≠ 0 := hθ.1.ne'
      simp only [g]; field_simp; ring
    rw [e, abs_mul, abs_neg, abs_inv, abs_of_pos hθ.1]
    rw [inv_mul_le_iff₀ hθ.1]
    calc _ ≤ K / 4 * (2 * δ) * (2 * δ - 2 * δ * (1 - θ)) := h
      _ = θ * (K * δ ^ 2) := by ring
  have hgi : IntegrableOn g (Set.Ioc (0 : ℝ) 1) := by
    refine (integrableOn_const (C := |δ * lapB (sb n) U x| + K * δ ^ 2) (by simp)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      have hc : Continuous fun θ : ℝ => heat (2 * δ * (1 - θ)) U x :=
        (continuous_heat hU.continuous hC₀).comp (f := fun θ : ℝ => (2 * δ * (1 - θ), x))
          (by fun_prop)
      exact ((continuousOn_inv₀ (G₀ := ℝ)).mono fun θ (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) =>
        (ne_of_gt hθ.1 : θ ≠ 0)).mul
        ((hc.sub continuous_const).continuousOn)
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun θ hθ => ?_)
      rw [Real.norm_eq_abs]
      have := hgb θ hθ
      calc |g θ| = |(g θ - -(δ * lapB (sb n) U x)) + -(δ * lapB (sb n) U x)| := by ring_nf
        _ ≤ |g θ - -(δ * lapB (sb n) U x)| + |-(δ * lapB (sb n) U x)| := abs_add_le _ _
        _ ≤ _ := by rw [abs_neg]; linarith
  have hint : ∫ θ in Set.Ioc (0 : ℝ) 1, g θ =
      ∫ θ in Set.Ioc (0 : ℝ) 1, (g θ - -(δ * lapB (sb n) U x)) + -(δ * lapB (sb n) U x) := by
    congr 1; ext θ; ring
  have hconst : ∫ _θ in Set.Ioc (0 : ℝ) 1, -(δ * lapB (sb n) U x) = -(δ * lapB (sb n) U x) := by
    rw [setIntegral_const, volume_Ioc_01, one_smul]
  have i2 : IntegrableOn (fun _ : ℝ => -(δ * lapB (sb n) U x)) (Set.Ioc (0 : ℝ) 1) :=
    integrableOn_const (by simp)
  have i1 : IntegrableOn (fun θ => g θ - -(δ * lapB (sb n) U x)) (Set.Ioc (0 : ℝ) 1) :=
    hgi.sub i2
  have hsplit := integral_add i1 i2
  have hb := abs_setIntegral_Ioc_le hgb
  unfold ptTerm
  change |-δ * (∫ θ in Set.Ioc (0 : ℝ) 1, g θ) - δ ^ 2 * lapB (sb n) U x| ≤ K * δ ^ 3
  rw [hint, hsplit, hconst]
  have e : -δ * ((∫ θ in Set.Ioc (0 : ℝ) 1, g θ - -(δ * lapB (sb n) U x)) +
      -(δ * lapB (sb n) U x)) - δ ^ 2 * lapB (sb n) U x =
      -δ * ∫ θ in Set.Ioc (0 : ℝ) 1, g θ - -(δ * lapB (sb n) U x) := by ring
  rw [e, abs_mul, abs_neg, abs_of_pos hδ]
  calc δ * |∫ θ in Set.Ioc (0 : ℝ) 1, g θ - -(δ * lapB (sb n) U x)| ≤ δ * (K * δ ^ 2) := by
        gcongr
    _ = K * δ ^ 3 := by ring

private lemma heat_add_mul {f g : Space n → ℝ} (hf : BddSmooth f) (hg : BddSmooth g) (a s : ℝ)
    (x : Space n) : heat s (fun z => f z + a * g z) x = heat s f x + a * heat s g x := by
  obtain ⟨Cf, hCf⟩ := hf.bound
  obtain ⟨Cg, hCg⟩ := (hg.const_mul a).bound
  rw [heat_add hf.continuous hCf (hg.const_mul a).continuous hCg]
  congr 1
  have := heat_smul (V := Space n) a g s x
  simpa only [smul_eq_mul] using this

/-- The second-order coefficient of `sTerm`, before simplification. -/
private noncomputable def nPre (V : Space n → ℝ) (x : Space n) : ℝ :=
  lapB (sb n) V x ^ 2 / 4 - V x * lapB (sb n) (lapB (sb n) V) x / 4 +
    lapB (sb n) (fun z => V z * lapB (sb n) V z) x / 2 -
    lapB (sb n) (lapB (sb n) (fun z => V z ^ 2)) x / 8

set_option maxHeartbeats 1000000 in -- combining seven Taylor remainders
/-- **The quadratic part**: `sTerm = δ² nPre + O(δ³)` for `0 < δ ≤ 1`. -/
private lemma abs_sTerm_sub_le {η : ℝ} {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (t : ℝ)
    (x : Space n) : ∃ C, ∀ δ, 0 < δ → δ ≤ 1 →
      |sTerm η r δ t x - δ ^ 2 * nPre (potV η r t) x| ≤ C * δ ^ 3 := by
  set V := potV η r t
  set L := lapB (sb n)
  have hV := hr.potV η t
  have hLV := bddSmooth_lapB hV
  have hL2V := bddSmooth_lapB hLV
  have hV2 : BddSmooth fun z => V z ^ 2 := by simpa only [sq] using hV.mul hV
  have hVLV : BddSmooth fun z => V z * L V z := hV.mul hLV
  have hLV2 : BddSmooth fun z => L V z ^ 2 := by simpa only [sq] using hLV.mul hLV
  have hVL2V : BddSmooth fun z => V z * L (L V) z := hV.mul hL2V
  -- bounds
  have bnd : ∀ {f : Space n → ℝ}, BddSmooth f → ∃ K, ∀ z, |f z| ≤ K := fun hf => by
    obtain ⟨K, hK⟩ := hf.bound; exact ⟨K, fun z => by rw [← Real.norm_eq_abs]; exact hK z⟩
  obtain ⟨K3V, hK3V⟩ := bnd (bddSmooth_lapB hL2V)
  obtain ⟨K3V2, hK3V2⟩ := bnd (bddSmooth_lapB (bddSmooth_lapB (bddSmooth_lapB hV2)))
  obtain ⟨K2, hK2⟩ := bnd (bddSmooth_lapB (bddSmooth_lapB hVLV))
  obtain ⟨K1a, hK1a⟩ := bnd (bddSmooth_lapB hLV2)
  obtain ⟨K1b, hK1b⟩ := bnd (bddSmooth_lapB hVL2V)
  obtain ⟨M0, hM0⟩ := bnd hV
  obtain ⟨M1, hM1⟩ := bnd hLV
  obtain ⟨M2, hM2⟩ := bnd hL2V
  have nn : ∀ {f : Space n → ℝ} {K : ℝ}, (∀ z, |f z| ≤ K) → 0 ≤ K := fun h =>
    (abs_nonneg _).trans (h 0)
  have hK3V0 := nn hK3V; have hK3V20 := nn hK3V2; have hK20 := nn hK2
  have hK1a0 := nn hK1a; have hK1b0 := nn hK1b
  have hM00 := nn hM0; have hM10 := nn hM1; have hM20 := nn hM2
  set k := K3V / 8
  have hk0 : 0 ≤ k := by positivity
  set c := M1 * M2 / 8 + M2 ^ 2 / 64 + k * (2 * (M0 + M1 + M2) + k)
  refine ⟨M0 * K3V + K3V2 / 8 + K2 / 4 + K1a / 8 + K1b / 8 + c + K3V2 / 2, fun δ hδ hδ1 => ?_⟩
  have hδ0 := hδ.le
  -- Taylor expansions at `x`
  have e1 := abs_heat_sub_sub_sub_le_B hV hK3V (by positivity : 0 ≤ 2 * δ) x
  have e2 := abs_heat_sub_sub_sub_le_B hV2 hK3V2 (by positivity : 0 ≤ 2 * δ) x
  have e3 := abs_heat_sub_sub_sub_le_B hV2 hK3V2 hδ0 x
  have e4 := abs_heat_sub_sub_le_B hVLV hK2 hδ0 x
  have e5 := abs_heat_sub_le_B hLV2 hK1a hδ0 x
  have e6 := abs_heat_sub_le_B hVL2V hK1b hδ0 x
  -- the expansion of `W = heat δ V` everywhere
  set W : Space n → ℝ := fun z => heat δ V z
  set E2 : Space n → ℝ := fun z => W z ^ 2 - (V z ^ 2 + δ * (V z * L V z) +
    δ ^ 2 / 4 * L V z ^ 2 + δ ^ 2 / 4 * (V z * L (L V) z))
  have hE2 : ∀ z, |E2 z| ≤ c * δ ^ 3 := by
    intro z
    set A := V z + δ / 2 * L V z + δ ^ 2 / 8 * L (L V) z
    set R := W z - A
    have hR : |R| ≤ k * δ ^ 3 := by
      have := abs_heat_sub_sub_sub_le_B hV hK3V hδ0 z
      simp only [R, A, W]
      calc _ = |heat δ V z - V z - δ / 2 * L V z - δ ^ 2 / 8 * L (L V) z| := by ring_nf
        _ ≤ K3V / 8 * δ ^ 3 := this
    have hA : |A| ≤ M0 + M1 + M2 := by
      have h1 := hM0 z; have h2 := hM1 z; have h3 := hM2 z
      have hd2 : δ ^ 2 ≤ 1 := by nlinarith
      calc |A| ≤ |V z| + |δ / 2 * L V z| + |δ ^ 2 / 8 * L (L V) z| := abs_add_three _ _ _
        _ ≤ M0 + M1 + M2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ / 2),
            abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 8)]
          have : δ / 2 * |L V z| ≤ M1 := by nlinarith [abs_nonneg (L V z)]
          have : δ ^ 2 / 8 * |L (L V) z| ≤ M2 := by nlinarith [abs_nonneg (L (L V) z)]
          linarith
    have e : E2 z = δ ^ 3 * (L V z * L (L V) z / 8 + δ * L (L V) z ^ 2 / 64) +
        R * (2 * A + R) := by
      simp only [E2, R, A]; ring
    rw [e]
    have hd3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0 hδ1
    have t1 : |δ ^ 3 * (L V z * L (L V) z / 8 + δ * L (L V) z ^ 2 / 64)| ≤
        δ ^ 3 * (M1 * M2 / 8 + M2 ^ 2 / 64) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      gcongr
      calc _ ≤ |L V z * L (L V) z / 8| + |δ * L (L V) z ^ 2 / 64| := abs_add_le _ _
        _ ≤ M1 * M2 / 8 + M2 ^ 2 / 64 := by
          rw [abs_div, abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos hδ]
          have h2 := hM1 z; have h3 := hM2 z
          have : |L V z| * |L (L V) z| ≤ M1 * M2 :=
            mul_le_mul h2 h3 (abs_nonneg _) hM10
          have : |L (L V) z| ^ 2 ≤ M2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
          have : δ * |L (L V) z| ^ 2 ≤ M2 ^ 2 := by nlinarith [sq_nonneg (|L (L V) z|)]
          rw [show |(8 : ℝ)| = 8 by norm_num, show |(64 : ℝ)| = 64 by norm_num]
          linarith
    have t2 : |R * (2 * A + R)| ≤ k * δ ^ 3 * (2 * (M0 + M1 + M2) + k) := by
      rw [abs_mul]
      have : |2 * A + R| ≤ 2 * (M0 + M1 + M2) + k := by
        calc _ ≤ |2 * A| + |R| := abs_add_le _ _
          _ ≤ 2 * (M0 + M1 + M2) + k := by
            rw [abs_mul, abs_two]
            have : |R| ≤ k := hR.trans (by nlinarith)
            linarith
      exact mul_le_mul hR this (abs_nonneg _) (by positivity)
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ δ ^ 3 * (M1 * M2 / 8 + M2 ^ 2 / 64) + k * δ ^ 3 * (2 * (M0 + M1 + M2) + k) :=
          add_le_add t1 t2
      _ = c * δ ^ 3 := by simp only [c]; ring
  -- linearity of the smoothing for `W²`
  obtain ⟨CV, hCV⟩ := hV.bound
  have hWc : Continuous W :=
    (continuous_heat hV.continuous hCV).comp (f := fun y => (δ, y)) (by fun_prop)
  have hP4 : BddSmooth fun z => V z ^ 2 + δ * (V z * L V z) + δ ^ 2 / 4 * L V z ^ 2 +
      δ ^ 2 / 4 * (V z * L (L V) z) :=
    ((hV2.add (hVLV.const_mul δ)).add (hLV2.const_mul _)).add (hVL2V.const_mul _)
  obtain ⟨CP, hCP⟩ := hP4.bound
  have hE2c : Continuous E2 := (hWc.pow 2).sub hP4.continuous
  have hlin : heat δ (fun z => W z ^ 2) x = heat δ (fun z => V z ^ 2) x +
      δ * heat δ (fun z => V z * L V z) x + δ ^ 2 / 4 * heat δ (fun z => L V z ^ 2) x +
      δ ^ 2 / 4 * heat δ (fun z => V z * L (L V) z) x + heat δ E2 x := by
    have e : (fun z => W z ^ 2) = fun z => (V z ^ 2 + δ * (V z * L V z) +
        δ ^ 2 / 4 * L V z ^ 2 + δ ^ 2 / 4 * (V z * L (L V) z)) + E2 z := by
      ext z; simp only [E2]; ring
    rw [e, heat_add hP4.continuous hCP hE2c (fun z => (Real.norm_eq_abs _).le.trans (hE2 z)),
      heat_add_mul ((hV2.add (hVLV.const_mul δ)).add (hLV2.const_mul _)) hVL2V,
      heat_add_mul (hV2.add (hVLV.const_mul δ)) hLV2, heat_add_mul hV2 hVLV]
  have hHE2 : |heat δ E2 x| ≤ c * δ ^ 3 := by
    rw [← Real.norm_eq_abs]
    exact norm_heat_le (fun z => (Real.norm_eq_abs _).le.trans (hE2 z)) _ _
  -- combine
  have key : sTerm η r δ t x - δ ^ 2 * nPre V x =
      -V x * (heat (2 * δ) V x - V x - 2 * δ / 2 * L V x - (2 * δ) ^ 2 / 8 * L (L V) x) +
      (heat δ (fun z => V z ^ 2) x - V x ^ 2 - δ / 2 * L (fun z => V z ^ 2) x -
        δ ^ 2 / 8 * L (L fun z => V z ^ 2) x) +
      δ * (heat δ (fun z => V z * L V z) x - V x * L V x - δ / 2 * L (fun z => V z * L V z) x) +
      δ ^ 2 / 4 * (heat δ (fun z => L V z ^ 2) x - L V x ^ 2) +
      δ ^ 2 / 4 * (heat δ (fun z => V z * L (L V) z) x - V x * L (L V) x) + heat δ E2 x -
      (heat (2 * δ) (fun z => V z ^ 2) x - V x ^ 2 - 2 * δ / 2 * L (fun z => V z ^ 2) x -
        (2 * δ) ^ 2 / 8 * L (L fun z => V z ^ 2) x) / 2 := by
    unfold sTerm nPre
    rw [hlin]
    ring
  rw [key]
  have b1 : |-V x * (heat (2 * δ) V x - V x - 2 * δ / 2 * L V x - (2 * δ) ^ 2 / 8 * L (L V) x)| ≤
      M0 * K3V * δ ^ 3 := by
    rw [abs_mul, abs_neg]
    calc _ ≤ M0 * (K3V / 8 * (2 * δ) ^ 3) := mul_le_mul (hM0 x) e1 (abs_nonneg _) hM00
      _ = _ := by ring
  have b3 := e3
  have b4 : |δ * (heat δ (fun z => V z * L V z) x - V x * L V x -
      δ / 2 * L (fun z => V z * L V z) x)| ≤ K2 / 4 * δ ^ 3 := by
    rw [abs_mul, abs_of_pos hδ]
    calc _ ≤ δ * (K2 / 4 * δ ^ 2) := by gcongr
      _ = _ := by ring
  have b5 : |δ ^ 2 / 4 * (heat δ (fun z => L V z ^ 2) x - L V x ^ 2)| ≤ K1a / 8 * δ ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 4)]
    calc _ ≤ δ ^ 2 / 4 * (K1a / 2 * δ) := by gcongr
      _ = _ := by ring
  have b6 : |δ ^ 2 / 4 * (heat δ (fun z => V z * L (L V) z) x - V x * L (L V) x)| ≤
      K1b / 8 * δ ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 4)]
    calc _ ≤ δ ^ 2 / 4 * (K1b / 2 * δ) := by gcongr
      _ = _ := by ring
  have b2 : |(heat (2 * δ) (fun z => V z ^ 2) x - V x ^ 2 - 2 * δ / 2 * L (fun z => V z ^ 2) x -
      (2 * δ) ^ 2 / 8 * L (L fun z => V z ^ 2) x) / 2| ≤ K3V2 / 2 * δ ^ 3 := by
    rw [abs_div, abs_two]
    calc _ ≤ K3V2 / 8 * (2 * δ) ^ 3 / 2 := by gcongr
      _ = _ := by ring
  obtain ⟨l1, u1⟩ := abs_le.mp b1
  obtain ⟨l2, u2⟩ := abs_le.mp b2
  obtain ⟨l3, u3⟩ := abs_le.mp b3
  obtain ⟨l4, u4⟩ := abs_le.mp b4
  obtain ⟨l5, u5⟩ := abs_le.mp b5
  obtain ⟨l6, u6⟩ := abs_le.mp b6
  obtain ⟨l7, u7⟩ := abs_le.mp hHE2
  rw [abs_le]
  constructor <;> linarith

/-! ### The quadratic correction in coordinates -/

/-- Directional derivatives of a `C²` function commute. -/
private lemma dir_comm {g : Space n → ℝ} (hg : ContDiff ℝ 2 g) (u w : Space n) :
    (fun z => fderiv ℝ (fun z => fderiv ℝ g z u) z w) =
      fun z => fderiv ℝ (fun z => fderiv ℝ g z w) z u := by
  ext z
  rw [fderiv_dir_apply hg, fderiv_dir_apply hg]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) w u

private lemma lapB_finset_sum {ι' : Type*} (S : Finset ι') {f : ι' → Space n → ℝ}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (x : Space n) :
    lapB (sb n) (fun z => ∑ i ∈ S, f i z) x = ∑ i ∈ S, lapB (sb n) (f i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [lapB_const]
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lapB_add (hf a) (ContDiff.sum fun i _ => hf i), ih]

/-- The Laplacian commutes with directional derivatives. -/
private lemma lapB_dir {V : Space n → ℝ} (hV : BddSmooth V) (i : Fin n) (x : Space n) :
    lapB (sb n) (fun z => fderiv ℝ V z (sb n i)) x = fderiv ℝ (lapB (sb n) V) x (sb n i) := by
  have hV3 : ContDiff ℝ 3 V := contDiff_infty.1 hV.1 3
  have hV2 : ContDiff ℝ 2 V := contDiff_infty.1 hV.1 2
  have hd : ∀ j, ContDiff ℝ 2 fun z => fderiv ℝ V z (sb n j) := fun j =>
    contDiff_infty.1 (hV.dir (sb n j)).1 2
  have hdd : ∀ j, Differentiable ℝ fun z => fderiv ℝ (fun z => fderiv ℝ V z (sb n j)) z (sb n j) :=
    fun j => ((hV.dir (sb n j)).dir (sb n j)).differentiable
  unfold lapB
  rw [fderiv_fun_sum (A := fun j z => fderiv ℝ (fun z => fderiv ℝ V z (sb n j)) z (sb n j))
    (fun j _ => hdd j x)]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- `∂ⱼ∂ⱼ∂ᵢ V = ∂ᵢ∂ⱼ∂ⱼ V`
  rw [dir_comm hV2 (sb n i) (sb n j)]
  exact (congrFun (dir_comm (hd j) (sb n j) (sb n i)) x).symm

/-- **Product-rule identity**: `nPre V = ((ΔV)² - H(V) : H(V)) / 2`. -/
private lemma nPre_eq {V : Space n → ℝ} (hV : BddSmooth V) (x : Space n) :
    nPre V x = (lapB (sb n) V x ^ 2 -
      ∑ i, ∑ j, fderiv ℝ (fun z => fderiv ℝ V z (sb n j)) x (sb n i) ^ 2) / 2 := by
  have hV2 : ContDiff ℝ 2 V := contDiff_infty.1 hV.1 2
  have hLV2 : ContDiff ℝ 2 (lapB (sb n) V) := contDiff_infty.1 (bddSmooth_lapB hV).1 2
  have hd2 : ∀ i, ContDiff ℝ 2 fun z => fderiv ℝ V z (sb n i) := fun i =>
    contDiff_infty.1 (hV.dir (sb n i)).1 2
  have hsq : (fun z => V z ^ 2) = fun z => V z * V z := by ext; ring
  have hLsq : lapB (sb n) (fun z => V z ^ 2) = fun z => 2 * (V z * lapB (sb n) V z) +
      2 * ∑ i, fderiv ℝ V z (sb n i) * fderiv ℝ V z (sb n i) := by
    ext z; rw [hsq, lapB_mul hV2 hV2]; ring
  have hsum2 : ContDiff ℝ 2 fun z => ∑ i, fderiv ℝ V z (sb n i) * fderiv ℝ V z (sb n i) :=
    ContDiff.sum fun i _ => (hd2 i).mul (hd2 i)
  have h3 : lapB (sb n) (lapB (sb n) (fun z => V z ^ 2)) x =
      2 * lapB (sb n) (fun z => V z * lapB (sb n) V z) x +
        2 * ∑ i, lapB (sb n) (fun z => fderiv ℝ V z (sb n i) * fderiv ℝ V z (sb n i)) x := by
    rw [hLsq, lapB_add (contDiff_const.mul (hV2.mul hLV2)) (contDiff_const.mul hsum2),
      lapB_const_mul _ (hV2.mul hLV2), lapB_const_mul _ hsum2,
      lapB_finset_sum _ (fun i => (hd2 i).mul (hd2 i))]
  have h1 := lapB_mul hV2 hLV2 x
  have h4 : ∀ i, lapB (sb n) (fun z => fderiv ℝ V z (sb n i) * fderiv ℝ V z (sb n i)) x =
      2 * (fderiv ℝ V x (sb n i) * fderiv ℝ (lapB (sb n) V) x (sb n i)) +
        2 * ∑ j, fderiv ℝ (fun z => fderiv ℝ V z (sb n j)) x (sb n i) ^ 2 := by
    intro i
    rw [lapB_mul (hd2 i) (hd2 i), lapB_dir hV i]
    have : ∀ j, fderiv ℝ (fun z => fderiv ℝ V z (sb n i)) x (sb n j) =
        fderiv ℝ (fun z => fderiv ℝ V z (sb n j)) x (sb n i) := fun j =>
      congrFun (dir_comm hV2 (sb n i) (sb n j)) x
    simp_rw [this]
    simp only [sq]
    ring
  unfold nPre
  rw [h3, h1]
  simp_rw [h4]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma sb_apply (i : Fin n) : sb n i = EuclideanSpace.single i 1 := by
  simp [sb]

private lemma bilinearIteratedFDerivTwo_single {f : Space n → ℝ} (hf : ContDiff ℝ 2 f) (x : Space n)
    (i j : Fin n) :
    bilinearIteratedFDerivTwo ℝ f x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fun z => fderiv ℝ f z (sb n j)) x (sb n i) := by
  rw [fderiv_dir_apply hf, sb_apply, sb_apply]
  rfl

/-- The model's quadratic correction is `nPre` of the slice. -/
private lemma quadraticCorrection_eq {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (x : Space n)
    (t : ℝ) : quadraticCorrection r x t = nPre (fun z => r z t) x := by
  have hrt := hr.slice t
  have h2 : ContDiff ℝ 2 fun z => r z t := contDiff_infty.1 hrt.1 2
  rw [nPre_eq hrt, quadraticCorrection, laplacian_eq_lapB h2]
  simp_rw [bilinearIteratedFDerivTwo_single h2]

/-- `N(V) = N(r)/η²` for `V = -r/η`. -/
private lemma nPre_potV {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (η : ℝ) (x : Space n) (t : ℝ) :
    nPre (potV η r t) x = (η ^ 2)⁻¹ * quadraticCorrection r x t := by
  have hrt := hr.slice t
  have h2 : ContDiff ℝ 2 fun z => r z t := contDiff_infty.1 hrt.1 2
  rw [quadraticCorrection_eq hr, nPre_eq (hr.potV η t), nPre_eq hrt, lapB_potV hr]
  have hd : ∀ i j, fderiv ℝ (fun z => fderiv ℝ (potV η r t) z (sb n j)) x (sb n i) =
      -(η⁻¹) * fderiv ℝ (fun z => fderiv ℝ (fun z => r z t) z (sb n j)) x (sb n i) := by
    intro i j
    have e : (fun z => fderiv ℝ (potV η r t) z (sb n j)) =
        fun z => -(η⁻¹) * fderiv ℝ (fun z => r z t) z (sb n j) :=
      funext fun z => fderiv_potV_apply hr η t z (sb n j)
    rw [e, fderiv_const_mul ((hrt.dir (sb n j)).differentiable x)]
    rfl
  simp_rw [hd, mul_pow, ← Finset.mul_sum]
  ring

/-! ### Time and space derivatives commute -/

section Commute

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma fderiv_dir_apply' {g : E → ℝ} (hg : ContDiff ℝ 2 g) (p v w : E) :
    fderiv ℝ (fun z => fderiv ℝ g z w) p v = fderiv ℝ (fderiv ℝ g) p v w := by
  have hfd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p (hfd p).hasFDerivAt
  rw [show (fun z => fderiv ℝ g z w) = (ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ g from rfl,
    h.fderiv]
  rfl

private lemma dir_comm' {g : E → ℝ} (hg : ContDiff ℝ 2 g) (u w : E) :
    (fun z => fderiv ℝ (fun z => fderiv ℝ g z u) z w) =
      fun z => fderiv ℝ (fun z => fderiv ℝ g z w) z u := by
  ext z
  rw [fderiv_dir_apply' hg, fderiv_dir_apply' hg]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) w u

private lemma contDiff_dir' {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (u : E) :
    ContDiff ℝ ∞ fun z => fderiv ℝ g z u :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

end Commute

private lemma fderiv_slice_apply {G : Space n × ℝ → ℝ} (hG : Differentiable ℝ G) (s : ℝ)
    (z v : Space n) : fderiv ℝ (fun z => G (z, s)) z v = fderiv ℝ G (z, s) (v, 0) := by
  have h1 : HasFDerivAt (fun z : Space n => (z, s)) (ContinuousLinearMap.inl ℝ (Space n) ℝ) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const s z)
  have h2 : HasFDerivAt (fun z => G (z, s))
      ((fderiv ℝ G (z, s)).comp (ContinuousLinearMap.inl ℝ (Space n) ℝ)) z :=
    (hG (z, s)).hasFDerivAt.comp z h1
  rw [h2.fderiv]
  rfl

private lemma deriv_slice {G : Space n × ℝ → ℝ} (hG : Differentiable ℝ G) (z : Space n) (s : ℝ) :
    deriv (fun s => G (z, s)) s = fderiv ℝ G (z, s) ((0 : Space n), (1 : ℝ)) := by
  have h1 : HasDerivAt (fun s : ℝ => (z, s)) ((0 : Space n), (1 : ℝ)) s :=
    (hasDerivAt_const s z).prodMk (hasDerivAt_id s)
  exact ((hG (z, s)).hasFDerivAt.comp_hasDerivAt s h1).deriv

private lemma lapB_slice {G : Space n × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (s : ℝ) (x : Space n) :
    lapB (sb n) (fun z => G (z, s)) x =
      ∑ i, fderiv ℝ (fun p => fderiv ℝ G p (sb n i, 0)) (x, s) (sb n i, 0) := by
  unfold lapB
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun z => fderiv ℝ (fun z => G (z, s)) z (sb n i)) =
      fun z => (fun p => fderiv ℝ G p (sb n i, 0)) (z, s) :=
    funext fun z => fderiv_slice_apply (hG.differentiable (by simp)) s z (sb n i)
  rw [e, fderiv_slice_apply ((contDiff_dir' hG _).differentiable (by simp))]

/-- `Δₓ ∂ₜ r = ∂ₜ Δₓ r` for a bounded smooth field. -/
private lemma lapB_timeDeriv {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (x : Space n) (t : ℝ) :
    lapB (sb n) (fun z => deriv (fun s => r z s) t) x =
      deriv (fun s => lapB (sb n) (fun z => r z s) x) t := by
  set R : Space n × ℝ → ℝ := fun p => r p.1 p.2
  have hR : ContDiff ℝ ∞ R := hr.1
  have hRd : Differentiable ℝ R := hR.differentiable (by simp)
  set et : Space n × ℝ := ((0 : Space n), (1 : ℝ))
  set Rt : Space n × ℝ → ℝ := fun p => fderiv ℝ R p et
  have hRt : ContDiff ℝ ∞ Rt := contDiff_dir' hR et
  have e1 : (fun z => deriv (fun s => r z s) t) = fun z => Rt (z, t) :=
    funext fun z => deriv_slice hRd z t
  rw [e1, lapB_slice hRt]
  have e2 : (fun s => lapB (sb n) (fun z => r z s) x) =
      fun s => ∑ i, fderiv ℝ (fun p => fderiv ℝ R p (sb n i, 0)) (x, s) (sb n i, 0) :=
    funext fun s => lapB_slice hR s x
  rw [e2]
  have hDi : ∀ i, ContDiff ℝ ∞ fun p => fderiv ℝ (fun p => fderiv ℝ R p (sb n i, 0)) p
      (sb n i, 0) := fun i => contDiff_dir' (contDiff_dir' hR _) _
  have hsum : HasDerivAt
      (fun s => ∑ i, fderiv ℝ (fun p => fderiv ℝ R p (sb n i, 0)) (x, s) (sb n i, 0))
      (∑ i, fderiv ℝ (fun p => fderiv ℝ (fun p => fderiv ℝ R p (sb n i, 0)) p (sb n i, 0))
        (x, t) et) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => (x, s)) et t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact ((hDi i).differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t h1
  rw [hsum.deriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hR2 : ContDiff ℝ 2 R := contDiff_infty.1 hR 2
  have hRi2 : ContDiff ℝ 2 fun p => fderiv ℝ R p (sb n i, 0) :=
    contDiff_infty.1 (contDiff_dir' hR _) 2
  -- `∂ᵢ∂ᵢ∂ₜ R = ∂ᵢ∂ₜ∂ᵢ R = ∂ₜ∂ᵢ∂ᵢ R`
  have c1 := dir_comm' hR2 (sb n i, 0) et
  have c2 := dir_comm' hRi2 (sb n i, 0) et
  simp only [Rt]
  rw [← c1]
  exact (congrFun c2 (x, t)).symm

/-- `ΔU = -∂ₜΔr/η`. -/
private lemma lapB_potU {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (η : ℝ) (x : Space n) (t : ℝ) :
    lapB (sb n) (potU η r t) x = -(η⁻¹) * deriv (fun s => Δ (fun z => r z s) x) t := by
  have hrt := hr.timeDeriv.slice t
  unfold potU
  rw [lapB_const_mul _ (contDiff_infty.1 hrt.1 2), lapB_timeDeriv hr]
  congr 2
  ext s
  exact (laplacian_eq_lapB (contDiff_infty.1 (hr.slice s).1 2) x).symm

/-! ### The anchor integrals: final forms -/

private lemma integral_coeff_one_eq {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ} (hr : BoundedSmooth r)
    (hcoeff : IsCoefficientHierarchy η r F) {δ : ℝ} (hδ : 0 < δ) (x : Space n) (t : ℝ) :
    ∫ y, F δ 1 x y t =
      -(1 / (δ * η)) * (r x t - (maxwellian n (2 * δ) ⋆ fun z => r z t) x) := by
  rw [integral_coeff_one hr hcoeff hδ x t, maxwellian_convolution (by positivity)
    (hr.slice t).continuous]
  have : heat (2 * δ) (potV η r t) x = -(η⁻¹) * heat (2 * δ) (fun z => r z t) x := by
    have := heat_smul (V := Space n) (-(η⁻¹)) (fun z => r z t) (2 * δ) x
    simp only [smul_eq_mul] at this
    exact this
  rw [this]
  unfold potV
  rw [one_div, mul_inv]
  ring

private lemma integral_coeff_one_asymp {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ} (hr : BoundedSmooth r)
    (hcoeff : IsCoefficientHierarchy η r F) (x : Space n) (t : ℝ) :
    ∃ C, ∀ δ, 0 < δ → |(∫ y, F δ 1 x y t) - η⁻¹ * Δ (fun z => r z t) x| ≤ C * δ := by
  have hV := hr.potV η t
  obtain ⟨K, hK⟩ := (bddSmooth_lapB (bddSmooth_lapB hV)).bound
  have hK' : ∀ z, |lapB (sb n) (lapB (sb n) (potV η r t)) z| ≤ K := fun z => by
    rw [← Real.norm_eq_abs]; exact hK z
  refine ⟨K, fun δ hδ => ?_⟩
  have h := abs_heat_sub_sub_le_B hV hK' (by positivity : 0 ≤ 2 * δ) x
  rw [integral_coeff_one hr hcoeff hδ x t, laplacian_eq_lapB (contDiff_infty.1 (hr.slice t).1 2)]
  have hl : η⁻¹ * lapB (sb n) (fun z => r z t) x = -lapB (sb n) (potV η r t) x := by
    rw [lapB_potV hr]; ring
  rw [hl]
  have e : δ⁻¹ * (potV η r t x - heat (2 * δ) (potV η r t) x) - -lapB (sb n) (potV η r t) x =
      -δ⁻¹ * (heat (2 * δ) (potV η r t) x - potV η r t x -
        2 * δ / 2 * lapB (sb n) (potV η r t) x) := by
    field_simp; ring
  rw [e, abs_mul, abs_neg, abs_inv, abs_of_pos hδ, inv_mul_le_iff₀ hδ]
  calc _ ≤ K / 4 * (2 * δ) ^ 2 := h
    _ = δ * (K * δ) := by ring

private lemma integral_coeff_two_asymp {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ} (hr : BoundedSmooth r)
    (hcoeff : IsCoefficientHierarchy η r F) (x : Space n) (t : ℝ) :
    ∃ C, ∀ δ, 0 < δ → δ ≤ 1 → |(∫ y, F δ 2 x y t) - ((η ^ 2)⁻¹ * quadraticCorrection r x t -
      η⁻¹ * deriv (fun s => Δ (fun z => r z s) x) t)| ≤ C * δ := by
  obtain ⟨CS, hCS⟩ := abs_sTerm_sub_le (η := η) hr t x
  obtain ⟨K, hK⟩ := (bddSmooth_lapB (bddSmooth_lapB (hr.potU η t))).bound
  have hK' : ∀ z, |lapB (sb n) (lapB (sb n) (potU η r t)) z| ≤ K := fun z => by
    rw [← Real.norm_eq_abs]; exact hK z
  refine ⟨CS + K, fun δ hδ hδ1 => ?_⟩
  have hS := hCS δ hδ hδ1
  have hP := abs_ptTerm_sub_le hr t hK' hδ x
  rw [integral_coeff_two hr hcoeff hδ x t]
  have e : (δ ^ 2)⁻¹ * (sTerm η r δ t x + ptTerm η r δ t x) -
      (nPre (potV η r t) x + lapB (sb n) (potU η r t) x) =
      (δ ^ 2)⁻¹ * ((sTerm η r δ t x - δ ^ 2 * nPre (potV η r t) x) +
        (ptTerm η r δ t x - δ ^ 2 * lapB (sb n) (potU η r t) x)) := by
    field_simp; ring
  have e2 : -(η⁻¹) * deriv (fun s => Δ (fun z => r z s) x) t =
      lapB (sb n) (potU η r t) x := (lapB_potU hr η x t).symm
  rw [show (η ^ 2)⁻¹ * quadraticCorrection r x t - η⁻¹ * deriv (fun s => Δ (fun z => r z s) x) t
      = nPre (potV η r t) x + lapB (sb n) (potU η r t) x by rw [nPre_potV hr, ← e2]; ring]
  rw [e, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < δ ^ 2), inv_mul_le_iff₀
    (by positivity)]
  calc _ ≤ |sTerm η r δ t x - δ ^ 2 * nPre (potV η r t) x| +
        |ptTerm η r δ t x - δ ^ 2 * lapB (sb n) (potU η r t) x| := abs_add_le _ _
    _ ≤ CS * δ ^ 3 + K * δ ^ 3 := add_le_add hS hP
    _ = δ ^ 2 * ((CS + K) * δ) := by ring

/-! ### The macroscopic density -/

private lemma integrable_coeff_anchor {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ} (hcoeff : IsCoefficientHierarchy η r F)
    {δ : ℝ} (hδ : 0 < δ) (j : Fin 3) (x : Space n) (t : ℝ) :
    Integrable fun y => F δ j x y t := by
  obtain ⟨-, -, hsy, -, -⟩ := hcoeff δ hδ
  obtain ⟨u, hu⟩ := hsy j x t
  have e : (fun y => F δ j x y t) = ⇑u := funext fun y => (hu y).symm
  rw [e]; exact u.integrable

private lemma obstacleDensity_decomp {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ} {f : ℝ → ℝ → Space n → Space n → ℝ → ℝ}
    (hcoeff : IsCoefficientHierarchy η r F) {γ δ : ℝ} (hδ : 0 < δ) (x : Space n) (t : ℝ)
    (hrem : Integrable fun y => expansionRemainder f F γ δ x y t) :
    obstacleDensity f γ δ x t = (∫ y, expansionRemainder f F γ δ x y t) +
      ((∫ y, F δ 0 x y t) + γ * (∫ y, F δ 1 x y t) + γ ^ 2 * (∫ y, F δ 2 x y t)) := by
  have i0 := integrable_coeff_anchor hcoeff hδ 0 x t
  have i1 := (integrable_coeff_anchor hcoeff hδ 1 x t).const_mul γ
  have i2 := (integrable_coeff_anchor hcoeff hδ 2 x t).const_mul (γ ^ 2)
  have i01 : Integrable fun y => F δ 0 x y t + γ * F δ 1 x y t := i0.add i1
  have i012 : Integrable fun y => F δ 0 x y t + γ * F δ 1 x y t + γ ^ 2 * F δ 2 x y t :=
    i01.add i2
  have e : (fun y => f γ δ x y t) = fun y => expansionRemainder f F γ δ x y t +
      (F δ 0 x y t + γ * F δ 1 x y t + γ ^ 2 * F δ 2 x y t) := by
    ext y; unfold expansionRemainder; ring
  unfold obstacleDensity
  rw [e, integral_add hrem i012, integral_add i01 i2, integral_add i0 i1, integral_const_mul,
    integral_const_mul]

private lemma eventually_Ioo_prod {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℝ × ℝ in (𝓝[Set.Ioi 0] 0) ×ˢ (𝓝[Set.Ioi 0] 0),
      0 < p.1 ∧ p.1 < ε ∧ 0 < p.2 ∧ p.2 < ε := by
  have h : ∀ᶠ a : ℝ in 𝓝[Set.Ioi 0] 0, 0 < a ∧ a < ε :=
    (Ioo_mem_nhdsGT hε : Set.Ioo (0 : ℝ) ε ∈ 𝓝[Set.Ioi 0] 0)
  filter_upwards [h.prod_mk h] with p hp
  exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩

/-- **The noisy expansion of the macroscopic density.** -/
private theorem noisy_expansion {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ} {f : ℝ → ℝ → Space n → Space n → ℝ → ℝ}
    (hr : BoundedSmooth r) (hcoeff : IsCoefficientHierarchy η r F)
    (hexp : HasStrongTetherExpansion f F) (x : Space n) (t : ℝ) :
    ∃ Eδ Eγ : ℝ × ℝ → ℝ,
      (∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 →
        obstacleDensity f p.1 p.2 x t - noisyApproximation η p.1 p.2 r x t = Eδ p + Eγ p) ∧
      Asymptotics.IsBigO ((𝓝[Set.Ioi 0] 0) ×ˢ (𝓝[Set.Ioi 0] 0)) Eδ
        (fun p : ℝ × ℝ => p.1 ^ 2 * p.2) ∧
      Asymptotics.IsBigO ((𝓝[Set.Ioi 0] 0) ×ˢ (𝓝[Set.Ioi 0] 0)) Eγ
        (fun p : ℝ × ℝ => p.1 ^ 3) := by
  set Eγ : ℝ × ℝ → ℝ := fun p => ∫ y, expansionRemainder f F p.1 p.2 x y t
  refine ⟨fun p => obstacleDensity f p.1 p.2 x t - noisyApproximation η p.1 p.2 r x t - Eγ p,
    Eγ, fun p _ _ => by ring, ?_, ?_⟩
  · obtain ⟨C, ε, hε, hCε⟩ := hexp.2 x t
    obtain ⟨C₂, hC₂⟩ := integral_coeff_two_asymp hr hcoeff x t
    refine Asymptotics.IsBigO.of_bound C₂ ?_
    filter_upwards [eventually_Ioo_prod (lt_min hε one_pos)] with p hp
    obtain ⟨hγ, hγε, hδ, hδε⟩ := hp
    have hδ1 : p.2 ≤ 1 := (hδε.trans_le (min_le_right _ _)).le
    have hγε' : p.1 < ε := hγε.trans_le (min_le_left _ _)
    have hδε' : p.2 < ε := hδε.trans_le (min_le_left _ _)
    have hrem := (hCε p.1 p.2 hγ hγε' hδ hδε').1
    change ‖obstacleDensity f p.1 p.2 x t - noisyApproximation η p.1 p.2 r x t - Eγ p‖ ≤ _
    rw [obstacleDensity_decomp hcoeff hδ x t hrem, integral_coeff_zero hcoeff hδ x t,
      integral_coeff_one_eq hr hcoeff hδ x t]
    have h2 := hC₂ p.2 hδ hδ1
    unfold noisyApproximation
    have e : (∫ y, expansionRemainder f F p.1 p.2 x y t) +
        (1 + p.1 * (-(1 / (p.2 * η)) * (r x t - (maxwellian n (2 * p.2) ⋆ fun z => r z t) x)) +
          p.1 ^ 2 * ∫ y, F p.2 2 x y t) -
        (1 - p.1 / (p.2 * η) * (r x t - (maxwellian n (2 * p.2) ⋆ fun z => r z t) x) -
          p.1 ^ 2 / η * deriv (fun s => Δ (fun z => r z s) x) t +
          p.1 ^ 2 / η ^ 2 * quadraticCorrection r x t) - Eγ p =
        p.1 ^ 2 * ((∫ y, F p.2 2 x y t) - ((η ^ 2)⁻¹ * quadraticCorrection r x t -
          η⁻¹ * deriv (fun s => Δ (fun z => r z s) x) t)) := by
      simp only [Eγ]; ring
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ p.1 ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ p.1 ^ 2 * p.2)]
    calc p.1 ^ 2 * |_| ≤ p.1 ^ 2 * (C₂ * p.2) := by gcongr
      _ = C₂ * (p.1 ^ 2 * p.2) := by ring
  · obtain ⟨C, ε, hε, hCε⟩ := hexp.2 x t
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_Ioo_prod hε] with p hp
    obtain ⟨hγ, hγε, hδ, hδε⟩ := hp
    have := (hCε p.1 p.2 hγ hγε hδ hδε).2
    rw [Real.norm_eq_abs (p.1 ^ 3), abs_of_nonneg (by positivity : 0 ≤ p.1 ^ 3)]
    exact this

private lemma tendsto_of_abs_sub_le {g : ℝ → ℝ} {a C : ℝ} (h : ∀ δ,
    0 < δ → δ ≤ 1 → |g δ - a| ≤ C * δ) :
    Filter.Tendsto g (𝓝[Set.Ioi 0] 0) (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Filter.Tendsto (fun δ : ℝ => C * δ) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
    have : Filter.Tendsto (fun δ : ℝ => C * δ) (𝓝 0) (𝓝 (C * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Filter.Eventually.of_forall fun δ => norm_nonneg _) ?_ hlim
  filter_upwards [(Ioo_mem_nhdsGT one_pos : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[Set.Ioi 0] 0)] with δ hδ
  rw [Real.norm_eq_abs]
  exact h δ hδ.1 hδ.2.le

/-- **The noiseless limit of the macroscopic density.** -/
private theorem noiseless_expansion {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ} {f : ℝ → ℝ → Space n → Space n → ℝ → ℝ}
    {ρzero : ℝ → Space n → ℝ → ℝ} (hr : BoundedSmooth r) (hcoeff : IsCoefficientHierarchy η r F)
    (hexp : HasStrongTetherExpansion f F)
    (hzero : ∀ (γ : ℝ), 0 < γ → ∀ (x : Space n) (t : ℝ),
      Filter.Tendsto (fun δ => obstacleDensity f γ δ x t) (𝓝[Set.Ioi 0] 0)
        (𝓝 (ρzero γ x t))) (x : Space n) (t : ℝ) :
    Asymptotics.IsBigO (𝓝[Set.Ioi 0] 0)
      (fun γ => ρzero γ x t - noiselessApproximation η γ r x t) (fun γ : ℝ => γ ^ 3) := by
  obtain ⟨C, ε, hε, hCε⟩ := hexp.2 x t
  obtain ⟨C₁, hC₁⟩ := integral_coeff_one_asymp hr hcoeff x t
  obtain ⟨C₂, hC₂⟩ := integral_coeff_two_asymp hr hcoeff x t
  set a := η⁻¹ * Δ (fun z => r z t) x
  set b := (η ^ 2)⁻¹ * quadraticCorrection r x t - η⁻¹ * deriv (fun s => Δ (fun z => r z s) x) t
  have hA : Filter.Tendsto (fun δ => ∫ y, F δ 1 x y t) (𝓝[Set.Ioi 0] 0) (𝓝 a) :=
    tendsto_of_abs_sub_le fun δ hδ _ => hC₁ δ hδ
  have hB : Filter.Tendsto (fun δ => ∫ y, F δ 2 x y t) (𝓝[Set.Ioi 0] 0) (𝓝 b) :=
    tendsto_of_abs_sub_le fun δ hδ hδ1 => hC₂ δ hδ hδ1
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [(Ioo_mem_nhdsGT hε : Set.Ioo (0 : ℝ) ε ∈ 𝓝[Set.Ioi 0] 0)] with γ hγ
  have hlim : Filter.Tendsto (fun δ => obstacleDensity f γ δ x t - 1 -
      γ * (∫ y, F δ 1 x y t) - γ ^ 2 * (∫ y, F δ 2 x y t)) (𝓝[Set.Ioi 0] 0)
      (𝓝 (ρzero γ x t - 1 - γ * a - γ ^ 2 * b)) :=
    (((hzero γ hγ.1 x t).sub tendsto_const_nhds).sub (tendsto_const_nhds.mul hA)).sub
      (tendsto_const_nhds.mul hB)
  have hbd : ∀ᶠ δ in 𝓝[Set.Ioi 0] 0, |obstacleDensity f γ δ x t - 1 -
      γ * (∫ y, F δ 1 x y t) - γ ^ 2 * (∫ y, F δ 2 x y t)| ≤ C * γ ^ 3 := by
    filter_upwards [(Ioo_mem_nhdsGT hε : Set.Ioo (0 : ℝ) ε ∈ 𝓝[Set.Ioi 0] 0)] with δ hδ
    have h := hCε γ δ hγ.1 hγ.2 hδ.1 hδ.2
    rw [obstacleDensity_decomp hcoeff hδ.1 x t h.1, integral_coeff_zero hcoeff hδ.1 x t]
    have e : (∫ y, expansionRemainder f F γ δ x y t) +
        (1 + γ * (∫ y, F δ 1 x y t) + γ ^ 2 * (∫ y, F δ 2 x y t)) - 1 -
        γ * (∫ y, F δ 1 x y t) - γ ^ 2 * (∫ y, F δ 2 x y t) =
        ∫ y, expansionRemainder f F γ δ x y t := by ring
    rw [e, ← Real.norm_eq_abs]
    exact h.2
  have hle := le_of_tendsto ((continuous_abs.tendsto _).comp hlim) hbd
  have e2 : ρzero γ x t - 1 - γ * a - γ ^ 2 * b =
      ρzero γ x t - noiselessApproximation η γ r x t := by
    unfold noiselessApproximation; simp only [a, b]; ring
  rw [e2] at hle
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by have := hγ.1; positivity : 0 < γ ^ 3)]
  exact hle

/-! ### Second-order expansion of `det (1 + s M)` -/

section DetExpansion

open Polynomial Matrix

private lemma coeff_zero_det_one_add_X_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    (det (1 + (X : ℝ[X]) • M.map C)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_det_add_X_smul, det_one, eval_one]

private lemma coeff_two_det_one_add_X_smul_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    (det (1 + (X : ℝ[X]) • (-M).map C)).coeff 2 = (det (1 + (X : ℝ[X]) • M.map C)).coeff 2 := by
  rw [coeff_det_one_add_X_smul_eq_sum_minors, coeff_det_one_add_X_smul_eq_sum_minors]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [show (-M).submatrix (Subtype.val : s → ι) Subtype.val =
      -(M.submatrix (Subtype.val : s → ι) Subtype.val) from rfl, det_neg, Fintype.card_coe,
    (Finset.mem_powersetCard.mp hs).2]
  ring

/-- The second coefficient of `det (1 + X M)`: `((tr M)² - tr (M²)) / 2`. -/
private lemma coeff_two_det_one_add_X_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    (det (1 + (X : ℝ[X]) • M.map C)).coeff 2 = (trace M ^ 2 - trace (M * M)) / 2 := by
  set P := det (1 + (X : ℝ[X]) • M.map C)
  set Pm := det (1 + (X : ℝ[X]) • (-M).map C)
  have hmn : (-M).map C = -(M.map C) := Matrix.map_neg _ (map_neg C) M
  have hmn2 : (-(M * M)).map C = -(M.map C * M.map C) := by
    rw [Matrix.map_neg _ (map_neg C), Matrix.map_mul]
  have h1 : (1 + (X : ℝ[X]) • M.map C) * (1 + (X : ℝ[X]) • (-M).map C) =
      1 + (X ^ 2 : ℝ[X]) • (-(M * M)).map C := by
    rw [hmn, hmn2]
    simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_neg, smul_neg, sq]
    abel
  have h2 : (1 + (X : ℝ[X]) • (-(M * M)).map C).map (expand ℝ 2) =
      1 + (X ^ 2 : ℝ[X]) • (-(M * M)).map C := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, map_add, map_mul, expand_X, expand_C]
    split_ifs <;> simp
  have hprod : P * Pm = expand ℝ 2 (det (1 + (X : ℝ[X]) • (-(M * M)).map C)) := by
    have hm := RingHom.map_det (expand ℝ 2 : ℝ[X] →+* ℝ[X]) (1 + (X : ℝ[X]) • (-(M * M)).map C)
    rw [← det_mul, h1]
    rw [show ((expand ℝ 2 : ℝ[X] →+* ℝ[X]) (det (1 + (X : ℝ[X]) • (-(M * M)).map C))) =
      expand ℝ 2 (det (1 + (X : ℝ[X]) • (-(M * M)).map C)) from rfl] at hm
    rw [hm, ← h2]
    rfl
  have h2 := congrArg (fun p => p.coeff 2) hprod
  have h3 : (expand ℝ 2 (det (1 + (X : ℝ[X]) • (-(M * M)).map C))).coeff 2 =
      (det (1 + (X : ℝ[X]) • (-(M * M)).map C)).coeff 1 := by
    simpa using coeff_expand_mul' (R := ℝ) two_pos (det (1 + (X : ℝ[X]) • (-(M * M)).map C)) 1
  rw [h3, coeff_det_one_add_X_smul_one, trace_neg, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h2
  have c0 : P.coeff 0 = 1 := coeff_zero_det_one_add_X_smul M
  have c0m : Pm.coeff 0 = 1 := coeff_zero_det_one_add_X_smul (-M)
  have c1 : P.coeff 1 = trace M := coeff_det_one_add_X_smul_one M
  have c1m : Pm.coeff 1 = -trace M := by
    rw [coeff_det_one_add_X_smul_one, trace_neg]
  have c2m : Pm.coeff 2 = P.coeff 2 := coeff_two_det_one_add_X_smul_neg M
  norm_num at h2
  rw [c0, c0m, c1, c1m, c2m] at h2
  linarith

/-- **Second-order expansion of `det (1 + s M)`.** -/
private lemma det_one_add_smul_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    ∃ q : ℝ → ℝ, Continuous q ∧ ∀ s : ℝ, det (1 + s • M) =
      1 + trace M * s + (trace M ^ 2 - trace (M * M)) / 2 * s ^ 2 + s ^ 3 * q s := by
  set P := det (1 + (X : ℝ[X]) • M.map C)
  refine ⟨fun s => (P.divX.divX.divX).eval s, Polynomial.continuous _, fun s => ?_⟩
  rw [det_one_add_smul s M]
  have h := congrArg (eval s) (divX_mul_X_add P.divX.divX)
  simp only [eval_add, eval_mul, eval_X, eval_C] at h
  have hc : P.divX.divX.coeff 0 = P.coeff 2 := by rw [coeff_divX, coeff_divX]
  rw [hc, coeff_two_det_one_add_X_smul] at h
  rw [← h]
  ring

end DetExpansion

/-- The Jacobian matrix of the displacement in the standard basis. -/
private noncomputable def hessMat (r : Space n → ℝ → ℝ) (t : ℝ) (x : Space n) : Matrix (Fin n)
    (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun z => fderiv ℝ (fun z => r z t) z (sb n i)) x (sb n j)

private lemma det_fderiv_displacement {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (η γ t : ℝ)
    (x : Space n) :
    (fderiv ℝ (displacement η γ r t) x).toLinearMap.det =
      Matrix.det (1 + (γ / η) • hessMat r t x) := by
  have h2 : ContDiff ℝ 2 fun z => r z t := contDiff_infty.1 (hr.slice t).1 2
  set H := ∑ i, (fderiv ℝ (fun z => fderiv ℝ (fun z => r z t) z (sb n i)) x).smulRight (sb n i)
  have hd : HasFDerivAt (displacement η γ r t) (ContinuousLinearMap.id ℝ (Space n) +
      (γ / η) • H) x :=
    (hasFDerivAt_id x).add ((hasFDerivAt_gradient h2 x).const_smul (γ / η))
  rw [hd.fderiv, ← LinearMap.det_toMatrix (sb n).toBasis]
  congr 1
  ext i j
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id,
    map_add, map_smul, LinearMap.toMatrix_id, Matrix.add_apply, Matrix.smul_apply]
  congr 2
  rw [LinearMap.toMatrix_apply]
  simp only [H, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply]
  rw [ContinuousLinearMap.toLinearMap_sum, LinearMap.sum_apply, map_sum]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, map_smul,
    OrthonormalBasis.repr_self]
  simp [hessMat, Finset.sum_apply, Pi.single_apply]

private lemma trace_hessMat {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (t : ℝ) (x : Space n) :
    Matrix.trace (hessMat r t x) = Δ (fun z => r z t) x := by
  rw [laplacian_eq_lapB (contDiff_infty.1 (hr.slice t).1 2)]
  rfl

private lemma trace_hessMat_sq {r : Space n → ℝ → ℝ} (hr : BoundedSmooth r) (t : ℝ) (x : Space n) :
    Matrix.trace (hessMat r t x * hessMat r t x) =
      ∑ i, ∑ j, (bilinearIteratedFDerivTwo ℝ (fun z => r z t) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) ^ 2 := by
  have h2 : ContDiff ℝ 2 fun z => r z t := contDiff_infty.1 (hr.slice t).1 2
  simp_rw [bilinearIteratedFDerivTwo_single h2]
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply, hessMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sq, congrFun (dir_comm h2 (sb n i) (sb n j)) x]

/-- **The noiseless limit is the Jacobian determinant of the displacement**, up to the time
derivative term. -/
private theorem det_expansion {η : ℝ} {r : Space n → ℝ → ℝ}
    {F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ} {f : ℝ → ℝ → Space n → Space n → ℝ → ℝ}
    {ρzero : ℝ → Space n → ℝ → ℝ} (hr : BoundedSmooth r) (hcoeff : IsCoefficientHierarchy η r F)
    (hexp : HasStrongTetherExpansion f F)
    (hzero : ∀ (γ : ℝ), 0 < γ → ∀ (x : Space n) (t : ℝ),
      Filter.Tendsto (fun δ => obstacleDensity f γ δ x t) (𝓝[Set.Ioi 0] 0)
        (𝓝 (ρzero γ x t))) (x : Space n) (t : ℝ) :
    Asymptotics.IsBigO (𝓝[Set.Ioi 0] 0)
      (fun γ => ρzero γ x t -
        ((fderiv ℝ (displacement η γ r t) x).toLinearMap.det -
          γ ^ 2 / η * deriv (fun s => (Δ (fun z => r z s)) x) t))
      (fun γ : ℝ => γ ^ 3) := by
  have h5 := noiseless_expansion hr hcoeff hexp hzero x t
  obtain ⟨q, hq, hdet⟩ := det_one_add_smul_expansion (hessMat r t x)
  -- the determinant remainder is `O(γ³)`
  have hq0 : ∀ᶠ γ in 𝓝[Set.Ioi 0] (0 : ℝ), |q (γ / η)| ≤ |q 0| + 1 := by
    have hc : Filter.Tendsto (fun γ : ℝ => q (γ / η)) (𝓝 0) (𝓝 (q (0 / η))) :=
      (hq.comp (continuous_id.div_const η)).tendsto 0
    rw [zero_div] at hc
    have := (hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).abs
    filter_upwards [this.eventually (gt_mem_nhds (lt_add_one |q 0|))] with γ hγ
    exact hγ.le
  have h6 : Asymptotics.IsBigO (𝓝[Set.Ioi 0] 0)
      (fun γ => noiselessApproximation η γ r x t -
        ((fderiv ℝ (displacement η γ r t) x).toLinearMap.det -
          γ ^ 2 / η * deriv (fun s => (Δ (fun z => r z s)) x) t))
      (fun γ : ℝ => γ ^ 3) := by
    refine Asymptotics.IsBigO.of_bound (|η⁻¹| ^ 3 * (|q 0| + 1)) ?_
    filter_upwards [hq0] with γ hγ
    rw [det_fderiv_displacement hr, hdet, trace_hessMat hr, trace_hessMat_sq hr]
    unfold noiselessApproximation quadraticCorrection
    have e : 1 + γ / η * Δ (fun z => r z t) x - γ ^ 2 / η * deriv (fun s => Δ
        (fun z => r z s) x) t +
        γ ^ 2 / η ^ 2 * ((Δ (fun z => r z t) x ^ 2 - ∑ i, ∑ j,
          bilinearIteratedFDerivTwo ℝ (fun z => r z t) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) ^ 2) / 2) -
        (1 + Δ (fun z => r z t) x * (γ / η) + (Δ (fun z => r z t) x ^ 2 - ∑ i, ∑ j,
          bilinearIteratedFDerivTwo ℝ (fun z => r z t) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) ^ 2) / 2 * (γ / η) ^ 2 + (γ / η) ^ 3 * q (γ / η) -
          γ ^ 2 / η * deriv (fun s => Δ (fun z => r z s) x) t) =
        -(γ ^ 3 * (η⁻¹ ^ 3 * q (γ / η))) := by
      ring
    rw [e, norm_neg, norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_pow, mul_comm (|γ| ^ 3)]
    gcongr
  have := h5.add h6
  refine this.congr_left fun γ => ?_
  ring

/-- **Quasi-static obstacle density under strong tethers.** Obstacles are tethered by linear springs
to anchor points $y$ distributed with density $\rho_A \equiv 1$. They are pushed by self-propelled
particles (SPPs) through a smooth even interaction kernel $\phi$. The obstacle distribution
$f(x, y, t)$ satisfies

$$ \partial_t f + \nabla_x \cdot (\tilde v f) = \frac{1}{\gamma}\, \nabla_x \cdot \big((x - y) f +
\delta \nabla_x f\big), \qquad \tilde v = -\frac{1}{\eta} \nabla_x \bar\rho_g, \quad \bar\rho_g =
\phi * \rho_g , $$

where $\gamma = \eta/\kappa > 0$ is the ratio of friction $\eta > 0$ to spring stiffness,
$\delta > 0$ is the scaled obstacle noise, and $\rho_g \ge 0$ is the SPP density, in dimension
$n \ge 1$; the convolution $\bar\rho_g = \phi * \rho_g$ exists. Expand
$f = f_0 + \gamma f_1 + \gamma^2 f_2 + O(\gamma^3)$, with $\int f\,dx = 1$ for each anchor.

Precisely, the statement assumes that $\bar\rho_g$ is smooth in $(x, t)$ and bounded with all its
derivatives; that for all $\gamma, \delta > 0$ the solution $f$ is smooth, nonnegative and
integrable in $x$ and in $y$; that for each $\delta > 0$ the coefficients $f_0, f_1, f_2$ are smooth
and Schwartz in $x$ and in $y$, with $\int f_0\,dx = 1$ and $\int f_1\,dx = \int f_2\,dx = 0$, and
solve $A_y f_0 = 0$, $A_y f_1 = \partial_t f_0 + \nabla_x \cdot (\tilde v f_0)$ and
$A_y f_2 = \partial_t f_1 + \nabla_x \cdot (\tilde v f_1)$, where
$A_y u = \nabla_x \cdot \big((x - y) u + \delta \nabla_x u\big)$; that the remainder
$f - f_0 - \gamma f_1 - \gamma^2 f_2$ is $O(\gamma^3)$ as $\gamma \to 0^+$ for each $\delta > 0$ and
all $x, y, t$, and that for each $(x, t)$ there are $C, \varepsilon > 0$ such that, for
$\gamma, \delta \in (0, \varepsilon)$, it is integrable in $y$ and its integral over $y$ is at most
$C\gamma^3$ in absolute value; and that for each $\gamma > 0$ the macroscopic density
$\rho_f = \int f\,dy$ has a limit $\rho_0$ as $\delta \to 0^+$ at every $(x, t)$.

**Theorem 2 and Lemma 2.** Write $M_\delta(z) = (2\pi\delta)^{-n/2} e^{-|z|^2/(2\delta)}$. Then
$f_0 = M_\delta(x - y)$. Because $\tilde v = \nabla V$ with $V = -\bar\rho_g/\eta$,

$$ f_1(x, y) = \frac{1}{\delta} M_\delta(x - y)\big(V(x) - (M_\delta * V)(y)\big). $$

Consequently the macroscopic obstacle density $\rho_f = \int f\,dy$ is

$$ \rho_f = 1 - \frac{\gamma}{\delta\eta}\big[\bar\rho_g - M_{2\delta} * \bar\rho_g\big] -
\frac{\gamma^2}{\eta}\, \partial_t \Delta_x \bar\rho_g + \frac{\gamma^2}{\eta^2} N(\bar\rho_g) +
O(\gamma^2 \delta) + O(\gamma^3), $$

with $N(\rho) = \tfrac{1}{2}\big((\Delta\rho)^2 - H(\rho) : H(\rho)\big)$, where $H$ is the Hessian.
The limit $\rho_0$ satisfies

$$ \rho_0 = 1 + \frac{\gamma}{\eta}\Delta_x \bar\rho_g - \frac{\gamma^2}{\eta}\partial_t \Delta_x
\bar\rho_g + \frac{\gamma^2}{\eta^2} N(\bar\rho_g) + O(\gamma^3), $$

which equals $\det J_Y - \tfrac{\gamma^2}{\eta}\partial_t \Delta_x \bar\rho_g + O(\gamma^3)$ for the
displacement map $Y(x) = x + \tfrac{\gamma}{\eta}\nabla_x \bar\rho_g(x)$. All remainders are
pointwise in $(x, t)$, as $(\gamma, \delta) \to (0^+, 0^+)$ for $\rho_f$ and as $\gamma \to 0^+$ for
$\rho_0$.

The hypotheses `_hn`, `_hη`, `_hφ`, `_hφeven`, `_hρg`, `_hconv` and `_hmodel` belong to the
source's setting but are not used: the conclusion follows from the bounds on $\bar\rho_g$ (`hr`),
the coefficient equations and masses (`hcoeff`), the expansion bounds (`hexpansion`) and the
limit $\rho_0$ (`hzero`).

Source: Aceves-Sanchez P, Degond P, Keaveny EE, Manhart A, Merino-Aceituno S, Peurichard D.
Large-scale dynamics of self-propelled particles moving through obstacles: model derivation and
pattern formation. *Bulletin of Mathematical Biology* 82 (2020) 129.
<https://doi.org/10.1007/s11538-020-00805-z>. PMCID: PMC7519010. -/
theorem strong_tether_obstacle_density (n : ℕ) (_hn : 0 < n)
    (η : ℝ) (_hη : 0 < η) (φ : Space n → ℝ) (ρg : Space n → ℝ → ℝ)
    (_hφ : ContDiff ℝ ∞ φ) (_hφeven : ∀ x, φ (-x) = φ x)
    (_hρg : ∀ x t, 0 ≤ ρg x t)
    (_hconv : ∀ t, ConvolutionExists φ (fun z => ρg z t)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume)
    (hr : BoundedSmooth (smoothedDensity φ ρg))
    (f : ℝ → ℝ → Space n → Space n → ℝ → ℝ)
    (F : ℝ → Fin 3 → Space n → Space n → ℝ → ℝ)
    (ρzero : ℝ → Space n → ℝ → ℝ)
    (_hmodel : IsObstacleModel η (smoothedDensity φ ρg) f)
    (hcoeff : IsCoefficientHierarchy η (smoothedDensity φ ρg) F)
    (hexpansion : HasStrongTetherExpansion f F)
    (hzero : ∀ (γ : ℝ), 0 < γ → ∀ (x : Space n) (t : ℝ),
      Tendsto (fun δ => obstacleDensity f γ δ x t) (𝓝[Set.Ioi 0] 0)
        (𝓝 (ρzero γ x t))) :
    (∀ (δ : ℝ), 0 < δ → ∀ z : Space n,
      maxwellian n δ z = (2 * Real.pi * δ) ^ (-(n : ℝ) / 2) *
        Real.exp (-‖z‖ ^ 2 / (2 * δ))) ∧
    (∀ (δ : ℝ), 0 < δ → ∀ (x y : Space n) (t : ℝ),
      F δ 0 x y t = maxwellian n δ (x - y)) ∧
    (∀ (δ : ℝ), 0 < δ → ∀ (x y : Space n) (t : ℝ),
      F δ 1 x y t = δ⁻¹ * maxwellian n δ (x - y) *
        ((-smoothedDensity φ ρg x t / η) -
          (maxwellian n δ ⋆ fun z => -smoothedDensity φ ρg z t / η) y)) ∧
    (∀ (x : Space n) (t : ℝ),
      ∃ Eδ Eγ : ℝ × ℝ → ℝ,
        (∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 →
          obstacleDensity f p.1 p.2 x t -
            noisyApproximation η p.1 p.2 (smoothedDensity φ ρg) x t = Eδ p + Eγ p) ∧
        Asymptotics.IsBigO ((𝓝[Set.Ioi 0] 0) ×ˢ (𝓝[Set.Ioi 0] 0))
          Eδ (fun p : ℝ × ℝ => p.1 ^ 2 * p.2) ∧
        Asymptotics.IsBigO ((𝓝[Set.Ioi 0] 0) ×ˢ (𝓝[Set.Ioi 0] 0))
          Eγ (fun p : ℝ × ℝ => p.1 ^ 3)) ∧
    (∀ (x : Space n) (t : ℝ),
      Asymptotics.IsBigO (𝓝[Set.Ioi 0] 0)
        (fun γ => ρzero γ x t -
          noiselessApproximation η γ (smoothedDensity φ ρg) x t)
        (fun γ : ℝ => γ ^ 3)) ∧
    (∀ (x : Space n) (t : ℝ),
      Asymptotics.IsBigO (𝓝[Set.Ioi 0] 0)
        (fun γ => ρzero γ x t -
          ((fderiv ℝ (displacement η γ (smoothedDensity φ ρg) t) x).toLinearMap.det -
            γ ^ 2 / η * deriv (fun s =>
              (Δ (fun z => smoothedDensity φ ρg z s)) x) t))
        (fun γ : ℝ => γ ^ 3)) := by
  refine ⟨fun δ hδ z => maxwellian_eq hδ z, fun δ hδ x y t => congrFun
      (coeff_zero_eq hcoeff hδ y t) x,
    fun δ hδ x y t => ?_, noisy_expansion hr hcoeff hexpansion,
    noiseless_expansion hr hcoeff hexpansion hzero, det_expansion hr hcoeff hexpansion hzero⟩
  have h := congrFun (coeff_one_eq hr hcoeff hδ y t) x
  have hc : Continuous fun z => -smoothedDensity φ ρg z t / η :=
    (hr.slice t).continuous.neg.div_const η
  rw [h, maxwellian_convolution hδ hc]
  have e : (fun z => -smoothedDensity φ ρg z t / η) =
      fun z => -(η⁻¹) * smoothedDensity φ ρg z t := by
    ext z; ring
  rw [e]
  unfold mx
  ring

end WantedExt.Biology.StrongTetherObstacleDensityWanted
