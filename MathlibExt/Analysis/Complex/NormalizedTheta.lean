/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RiemannTheta
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The normalized theta function of a period matrix

Let `τ` be in the Siegel upper half space `𝔖_g` and `y = Im τ`. Every `z ∈ ℂ^g` is uniquely
`z = τ p + q` with `p, q ∈ ℝ^g`, namely `p = y⁻¹ Im z` and `q = Re z - (Re τ) p`. The normalized
theta function is
`F_τ(z) = det(2y)^{1/4} ∑_{n ∈ ℤ^g} exp(iπ ᵗ(n + p) τ (n + p) + 2iπ ᵗn q)`,
and, with the Appell–Humbert data `H(z, z') = ᵗz̄ y⁻¹ z'` and `χ(τ m + n) = (-1)^{ᵗm n}`, the
function `ϑ_τ(z) = F_τ(z) exp(π/2 ᵗz y⁻¹ z - iπ ᵗp τ p)` is a theta function for `(H, χ)`.
This follows É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, §8, pp. 395–397, where `F_τ` is used for `τ` in Siegel's
fundamental domain; the results here hold for every `τ ∈ 𝔖_g`, as their proofs only use that `τ`
is symmetric with `Im τ` positive definite.

## Main definitions

* `Siegel.coordP τ z`, `Siegel.coordQ τ z`: the real coordinates `p, q` with `z = τ p + q`.
* `Siegel.normalizedTheta τ z`: `F_τ(z)`.
* `Siegel.appellHumbertForm τ z z'`: `H(z, z') = ᵗz̄ y⁻¹ z'`.
* `Siegel.appellHumbertChar m n`: `χ(τ m + n) = (-1)^{ᵗm n}`.
* `Siegel.appellHumbertTheta τ z`: `ϑ_τ(z) = F_τ(z) exp(π/2 ᵗz y⁻¹ z - iπ ᵗp τ p)`.

## Main results

* `Siegel.existsUnique_mulVec_add`: `z = τ p + q` for exactly one pair `(p, q)` of real vectors.
* `Siegel.normalizedTheta_eq`: `F_τ(z) = det(2y)^{1/4} exp(iπ ᵗp τ p) θ(τ, z)`.
* `Siegel.hasSum_normalizedTheta`: the series of `F_τ(z)` converges absolutely.
* `Siegel.continuous_normalizedTheta`, `Siegel.continuous_normalizedTheta_mulVec_add`: `F_τ` is
  continuous in `z`, and in `(p, q)`.
* `Siegel.normalizedTheta_add_lattice`: `F_τ(z + τ m + n) = F_τ(z) exp(-2iπ ᵗm q)` for
  `m, n ∈ ℤ^g`; `Siegel.norm_normalizedTheta_add_lattice`: `|F_τ|` is invariant under
  `ℤ^g + τ ℤ^g`.
* `Siegel.norm_appellHumbertTheta`: `|ϑ_τ(z)| = |F_τ(z)| exp(π/2 H(z, z))`.
* `Siegel.appellHumbertTheta_eq`: `ϑ_τ(z) = det(2y)^{1/4} exp(π/2 ᵗz y⁻¹ z) θ(τ, z)`;
  `Siegel.differentiable_appellHumbertTheta`: `ϑ_τ` is holomorphic.
* `Siegel.appellHumbertTheta_add_lattice`:
  `ϑ_τ(z + ω) = ϑ_τ(z) χ(ω) exp(π H(ω, z) + π/2 H(ω, ω))` for `ω = τ m + n`, `m, n ∈ ℤ^g`.
* `Siegel.integral_norm_sq_normalizedTheta`: `∫_{[0, 1)^g × [0, 1)^g} |F_τ(τ p + q)|² dp dq = 1`.
* `Matrix.PosDef.integral_exp_neg_two_pi_dotProduct_mulVec`:
  `∫_{ℝ^g} exp(-2π ᵗp y p) dp = det(2y)^{-1/2}` for positive definite `y`.
* `Siegel.thetaNorm_eq_two_rpow_mul_norm_normalizedTheta`,
  `Siegel.thetaNorm_sq_eq_two_rpow_mul_norm_sq_normalizedTheta`: `‖θ‖(τ, z) = 2^{-g/4} |F_τ(z)|`,
  so `‖θ‖(τ, z)² = 2^{-g/2} |F_τ(z)|²`.
* `Siegel.integral_thetaNorm_sq_mulVec_add`:
  `∫_{[0, 1)^g × [0, 1)^g} ‖θ‖(τ, τ p + q)² dp dq = 2^{-g/2}`.
* `Siegel.normalizedTheta_properties_of_mem_fundamentalDomain`: for `τ` in Siegel's fundamental
  domain, the `L²` normalization of `F_τ`, the theta function `ϑ_τ` for the Appell–Humbert data and
  its absolute value, in one statement.
-/

@[expose] public section

open Complex Matrix MeasureTheory
open scoped Real
open Javanpeykar (riemannTheta)

namespace Siegel

variable {g : ℕ}

/-! ### The real coordinates `z = τ p + q` -/

/-- The first real coordinate `p = y⁻¹ Im z` of `z ∈ ℂ^g` with respect to a `g × g` complex
matrix `τ`, with `y = Im τ`. For `τ ∈ 𝔖_g`, `z = τ p + q` with `q = Siegel.coordQ τ z`
(`Siegel.mulVec_coordP_add_coordQ`). -/
noncomputable def coordP (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : Fin g → ℝ :=
  (τ.map im)⁻¹ *ᵥ (im ∘ z)

/-- The second real coordinate `q = Re z - (Re τ) p` of `z ∈ ℂ^g` with respect to a `g × g`
complex matrix `τ`, with `p = Siegel.coordP τ z`. -/
noncomputable def coordQ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : Fin g → ℝ :=
  re ∘ z - (τ.map re) *ᵥ coordP τ z

/-- For a real vector `v`, `Re(τ v) = (Re τ) v`. -/
theorem re_comp_mulVec_ofReal (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) :
    re ∘ (τ *ᵥ (ofReal ∘ v)) = (τ.map re) *ᵥ v := by
  ext i
  simp [mulVec, dotProduct, re_sum]

/-- For a real vector `v`, `Im(τ v) = (Im τ) v`. -/
theorem im_comp_mulVec_ofReal (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) :
    im ∘ (τ *ᵥ (ofReal ∘ v)) = (τ.map im) *ᵥ v := by
  ext i
  simp [mulVec, dotProduct, im_sum]

/-- For `τ ∈ 𝔖_g`, `Im τ` is invertible. -/
theorem isUnit_det_im {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g) :
    IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.mpr hτ.2.det_pos.ne'

/-- **Existence of the real coordinates**: for `τ ∈ 𝔖_g` and `z ∈ ℂ^g`, `z = τ p + q` with
`p = Siegel.coordP τ z` and `q = Siegel.coordQ τ z`. -/
theorem mulVec_coordP_add_coordQ {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (z : Fin g → ℂ) : τ *ᵥ (ofReal ∘ coordP τ z) + ofReal ∘ coordQ τ z = z := by
  have hy := mul_nonsing_inv _ (isUnit_det_im hτ)
  ext i
  apply Complex.ext
  · have := congrFun (re_comp_mulVec_ofReal τ (coordP τ z)) i
    simp only [Function.comp_apply] at this
    simp [coordQ, this]
  · have := congrFun (im_comp_mulVec_ofReal τ (coordP τ z)) i
    simp only [Function.comp_apply] at this
    simp only [Pi.add_apply, add_im, Function.comp_apply, ofReal_im, add_zero]
    rw [this, coordP, mulVec_mulVec, hy, one_mulVec]
    rfl

/-- **Uniqueness of the real coordinates**: for `τ ∈ 𝔖_g`, if `z = τ p + q` with
`p, q ∈ ℝ^g`, then `p = Siegel.coordP τ z` and `q = Siegel.coordQ τ z`. -/
theorem eq_coordP_coordQ {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    {z : Fin g → ℂ} {p q : Fin g → ℝ} (h : τ *ᵥ (ofReal ∘ p) + ofReal ∘ q = z) :
    p = coordP τ z ∧ q = coordQ τ z := by
  have hy := nonsing_inv_mul _ (isUnit_det_im hτ)
  have him : im ∘ z = (τ.map im) *ᵥ p := by
    ext i
    have := congrFun (im_comp_mulVec_ofReal τ p) i
    simp only [Function.comp_apply] at this
    simp [← h, this]
  have hre : re ∘ z = (τ.map re) *ᵥ p + q := by
    ext i
    have := congrFun (re_comp_mulVec_ofReal τ p) i
    simp only [Function.comp_apply] at this
    simp [← h, this]
  have hp : p = coordP τ z := by
    rw [coordP, him, mulVec_mulVec, hy, one_mulVec]
  refine ⟨hp, ?_⟩
  rw [coordQ, hre, ← hp]
  abel

/-- **The decomposition `z = τ p + q`**: for `τ ∈ 𝔖_g`, every `z ∈ ℂ^g` is `τ p + q` for exactly
one pair `(p, q)` of real vectors.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, §8, p. 395. -/
theorem existsUnique_mulVec_add {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (z : Fin g → ℂ) :
    ∃! pq : (Fin g → ℝ) × (Fin g → ℝ), τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2 = z := by
  refine ⟨(coordP τ z, coordQ τ z), mulVec_coordP_add_coordQ hτ z, fun pq h ↦ ?_⟩
  obtain ⟨hp, hq⟩ := eq_coordP_coordQ hτ h
  exact Prod.ext hp hq

theorem coordP_mulVec_add {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (p q : Fin g → ℝ) : coordP τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q) = p :=
  (eq_coordP_coordQ hτ rfl).1.symm

theorem coordQ_mulVec_add {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (p q : Fin g → ℝ) : coordQ τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q) = q :=
  (eq_coordP_coordQ hτ rfl).2.symm

theorem continuous_coordP (τ : Matrix (Fin g) (Fin g) ℂ) : Continuous (coordP τ) := by
  unfold coordP
  fun_prop

/-! ### The normalized theta function -/

/-- The term `exp(iπ ᵗ(n + p) τ (n + p) + 2iπ ᵗn q)` of the series of the normalized theta
function, for `p, q ∈ ℝ^g` and `n ∈ ℤ^g`. -/
noncomputable def normalizedThetaTerm (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℝ)
    (n : Fin g → ℤ) : ℂ :=
  cexp (π * I * ((ofReal ∘ fun i ↦ (n i : ℝ) + p i) ⬝ᵥ τ *ᵥ (ofReal ∘ fun i ↦ (n i : ℝ) + p i)) +
    2 * π * I * ((ofReal ∘ fun i ↦ (n i : ℝ)) ⬝ᵥ (ofReal ∘ q)))

/-- **The normalized theta function**
`F_τ(z) = det(2y)^{1/4} ∑_{n ∈ ℤ^g} exp(iπ ᵗ(n + p) τ (n + p) + 2iπ ᵗn q)`, with `y = Im τ`,
`p = Siegel.coordP τ z` and `q = Siegel.coordQ τ z`. For `τ ∈ 𝔖_g`, `z = τ p + q`
(`Siegel.mulVec_coordP_add_coordQ`) and the series converges absolutely
(`Siegel.hasSum_normalizedTheta`). For other `τ` the value is the same formula, with Mathlib's
`tsum` and real power; there `p` and `q` need not decompose `z`.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, §8, p. 395. -/
noncomputable def normalizedTheta (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  (((2 : ℝ) • τ.map im).det ^ (1 / 4 : ℝ) : ℝ) *
    ∑' n : Fin g → ℤ, normalizedThetaTerm τ (coordP τ z) (coordQ τ z) n

/-- **The raw summand identity.** For symmetric `τ` and real vectors `p`, `q`,
`normalizedThetaTerm τ p q n` is `exp(iπ ᵗp τ p)` times the term of index `n` of the series of
`θ(τ, τ p + q)`. The left side is the term of index `n` of `F_τ(τ p + q)` only when `p` and `q` are
the real coordinates of `τ p + q`, as for `τ ∈ 𝔖_g`. -/
theorem normalizedThetaTerm_eq (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm)
    (p q : Fin g → ℝ) (n : Fin g → ℤ) :
    normalizedThetaTerm τ p q n =
      cexp (π * I * ((ofReal ∘ p) ⬝ᵥ τ *ᵥ (ofReal ∘ p))) *
        thetaTerm τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q) fun i ↦ (n i : ℝ) := by
  rw [normalizedThetaTerm, thetaTerm, ← Complex.exp_add]
  congr 1
  set a : Fin g → ℂ := ofReal ∘ fun i ↦ (n i : ℝ)
  set b : Fin g → ℂ := ofReal ∘ p
  have hab : (ofReal ∘ fun i ↦ (n i : ℝ) + p i) = a + b := by
    ext i; simp [a, b]
  have hsym : b ⬝ᵥ τ *ᵥ a = a ⬝ᵥ τ *ᵥ b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  simp only [hab, mulVec_add, dotProduct_add, add_dotProduct]
  rw [hsym]
  ring

/-- **The normalized theta function through the Riemann theta function**: for `τ ∈ 𝔖_g`,
`F_τ(z) = det(2y)^{1/4} exp(iπ ᵗp τ p) θ(τ, z)`, with `z = τ p + q`.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Lemme 8.2, p. 397. -/
theorem normalizedTheta_eq {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (z : Fin g → ℂ) :
    normalizedTheta τ z = (((2 : ℝ) • τ.map im).det ^ (1 / 4 : ℝ) : ℝ) *
      cexp (π * I * ((ofReal ∘ coordP τ z) ⬝ᵥ τ *ᵥ (ofReal ∘ coordP τ z))) *
        riemannTheta z τ := by
  rw [normalizedTheta, riemannTheta_eq_tsum_thetaTerm, mul_assoc, ← tsum_mul_left (a := cexp _)]
  refine congrArg _ (tsum_congr fun n ↦ ?_)
  rw [normalizedThetaTerm_eq τ hτ.1, mulVec_coordP_add_coordQ hτ]

/-- For `τ ∈ 𝔖_g` and `p, q ∈ ℝ^g`, the series of `F_τ(τ p + q)` converges absolutely. -/
theorem summable_norm_normalizedThetaTerm {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (p q : Fin g → ℝ) :
    Summable fun n ↦ ‖normalizedThetaTerm τ p q n‖ := by
  simp_rw [normalizedThetaTerm_eq τ hτ.1, norm_mul]
  exact (Javanpeykar.summable_norm_riemannTheta_term τ hτ.2 _).mul_left _

/-- **The series of the normalized theta function converges absolutely** for `τ ∈ 𝔖_g`, with
sum `F_τ(z)`. -/
theorem hasSum_normalizedTheta {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (z : Fin g → ℂ) :
    HasSum (fun n ↦ (((2 : ℝ) • τ.map im).det ^ (1 / 4 : ℝ) : ℝ) *
      normalizedThetaTerm τ (coordP τ z) (coordQ τ z) n) (normalizedTheta τ z) :=
  ((summable_norm_normalizedThetaTerm hτ _ _).of_norm.hasSum).mul_left _

/-- The printed series with any decomposition: for `τ ∈ 𝔖_g` and `p, q ∈ ℝ^g`,
`F_τ(τ p + q) = det(2y)^{1/4} ∑_{n ∈ ℤ^g} exp(iπ ᵗ(n + p) τ (n + p) + 2iπ ᵗn q)`. -/
theorem normalizedTheta_mulVec_add {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (p q : Fin g → ℝ) :
    normalizedTheta τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q) =
      (((2 : ℝ) • τ.map im).det ^ (1 / 4 : ℝ) : ℝ) *
        ∑' n : Fin g → ℤ, normalizedThetaTerm τ p q n := by
  rw [normalizedTheta, coordP_mulVec_add hτ, coordQ_mulVec_add hτ]

/-- **The normalized theta function is continuous** on `ℂ^g`, for `τ ∈ 𝔖_g`. -/
theorem continuous_normalizedTheta {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g) :
    Continuous (normalizedTheta τ) := by
  refine Continuous.congr ?_ fun z ↦ (normalizedTheta_eq hτ z).symm
  have hp : Continuous fun z ↦ ofReal ∘ coordP τ z :=
    continuous_pi fun i ↦ continuous_ofReal.comp ((continuous_apply i).comp (continuous_coordP τ))
  refine (continuous_const.mul (Continuous.cexp (continuous_const.mul ?_))).mul
    (differentiable_riemannTheta hτ).continuous
  exact hp.dotProduct (continuous_const.matrix_mulVec hp)

/-- **The normalized theta function is continuous in `(p, q)`**: for `τ ∈ 𝔖_g`, the map
`(p, q) ↦ F_τ(τ p + q)` on `ℝ^g × ℝ^g` is continuous. -/
theorem continuous_normalizedTheta_mulVec_add {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) :
    Continuous fun pq : (Fin g → ℝ) × (Fin g → ℝ) ↦
      normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2) := by
  refine (continuous_normalizedTheta hτ).comp ?_
  have h1 : Continuous fun pq : (Fin g → ℝ) × (Fin g → ℝ) ↦ ofReal ∘ pq.1 :=
    continuous_pi fun i ↦ continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)
  have h2 : Continuous fun pq : (Fin g → ℝ) × (Fin g → ℝ) ↦ ofReal ∘ pq.2 :=
    continuous_pi fun i ↦ continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)
  exact (continuous_const.matrix_mulVec h1).add h2

/-! ### Translation by the period lattice -/

/-- Reindexing the term of `F_τ` at `(p + m, q + n)` by `k ↦ k - m`, for `m, n ∈ ℤ^g`. -/
theorem normalizedThetaTerm_add_intCast (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℝ)
    (m n k : Fin g → ℤ) :
    normalizedThetaTerm τ (p + fun i ↦ (m i : ℝ)) (q + fun i ↦ (n i : ℝ)) (k - m) =
      normalizedThetaTerm τ p q k *
        cexp (-2 * π * I * ((fun i ↦ (m i : ℂ)) ⬝ᵥ (ofReal ∘ q))) := by
  rw [normalizedThetaTerm, normalizedThetaTerm, ← Complex.exp_add]
  have h1 : (fun i ↦ (((k - m) i : ℤ) : ℝ) + (p + fun i ↦ (m i : ℝ)) i) =
      fun i ↦ (k i : ℝ) + p i := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub]; ring
  have h2 : (ofReal ∘ fun i ↦ (((k - m) i : ℤ) : ℝ)) ⬝ᵥ (ofReal ∘ (q + fun i ↦ (n i : ℝ))) =
      (ofReal ∘ fun i ↦ (k i : ℝ)) ⬝ᵥ (ofReal ∘ q) - (fun i ↦ (m i : ℂ)) ⬝ᵥ (ofReal ∘ q) +
        ((∑ i, (k i - m i) * n i : ℤ) : ℂ) := by
    simp only [dotProduct, Function.comp_apply, Pi.sub_apply, Pi.add_apply]
    push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h1, h2, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨∑ i, (k i - m i) * n i, by ring⟩

/-- **Translating the normalized theta function in `(p, q)`**: for `m, n ∈ ℤ^g`, the series of
`F_τ` at `(p + m, q + n)` is `exp(-2iπ ᵗm q)` times the series at `(p, q)`. -/
theorem tsum_normalizedThetaTerm_add_intCast (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℝ)
    (m n : Fin g → ℤ) :
    ∑' k, normalizedThetaTerm τ (p + fun i ↦ (m i : ℝ)) (q + fun i ↦ (n i : ℝ)) k =
      (∑' k, normalizedThetaTerm τ p q k) *
        cexp (-2 * π * I * ((fun i ↦ (m i : ℂ)) ⬝ᵥ (ofReal ∘ q))) := by
  rw [← tsum_mul_right, ← (Equiv.subRight m).tsum_eq
    (normalizedThetaTerm τ (p + fun i ↦ (m i : ℝ)) (q + fun i ↦ (n i : ℝ)))]
  exact tsum_congr fun k ↦ normalizedThetaTerm_add_intCast τ p q m n k

/-- For `τ ∈ 𝔖_g`, the real coordinates of `z + τ m + n`, for `m, n ∈ ℤ^g`, are
`(p + m, q + n)`. -/
theorem coordP_coordQ_add_lattice {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (z : Fin g → ℂ) (m n : Fin g → ℤ) :
    coordP τ z + (fun i ↦ (m i : ℝ)) =
        coordP τ (z + (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ))) ∧
      coordQ τ z + (fun i ↦ (n i : ℝ)) =
        coordQ τ (z + (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ))) := by
  refine eq_coordP_coordQ hτ ?_
  have e1 : ofReal ∘ (coordP τ z + fun i ↦ (m i : ℝ)) =
      ofReal ∘ coordP τ z + fun i ↦ (m i : ℂ) := by
    ext i; simp
  have e2 : ofReal ∘ (coordQ τ z + fun i ↦ (n i : ℝ)) =
      ofReal ∘ coordQ τ z + fun i ↦ (n i : ℂ) := by
    ext i; simp
  rw [e1, e2, mulVec_add]
  conv_rhs => rw [← mulVec_coordP_add_coordQ hτ z]
  abel

/-- For `τ ∈ 𝔖_g`, the coordinate `p` of a lattice vector `τ m + n` is `m`. -/
theorem coordP_lattice {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (m n : Fin g → ℤ) :
    coordP τ (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ)) = fun i ↦ (m i : ℝ) := by
  have := coordP_mulVec_add hτ (fun i ↦ (m i : ℝ)) (fun i ↦ (n i : ℝ))
  simpa [Function.comp_def] using this

/-- **The translation relation of the normalized theta function**: for `τ ∈ 𝔖_g`, `z = τ p + q`
and `ω = τ m + n` with `m, n ∈ ℤ^g`, `F_τ(z + ω) = F_τ(z) exp(-2iπ ᵗm q)`.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Lemme 8.2, pp. 396–397. -/
theorem normalizedTheta_add_lattice {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (z : Fin g → ℂ) (m n : Fin g → ℤ) :
    normalizedTheta τ (z + (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ))) =
      normalizedTheta τ z * cexp (-2 * π * I * ((fun i ↦ (m i : ℂ)) ⬝ᵥ (ofReal ∘ coordQ τ z))) := by
  obtain ⟨hp, hq⟩ := coordP_coordQ_add_lattice hτ z m n
  rw [normalizedTheta, normalizedTheta, ← hp, ← hq, tsum_normalizedThetaTerm_add_intCast]
  exact (mul_assoc _ _ _).symm

/-- **`|F_τ|` is invariant under the period lattice** `ℤ^g + τ ℤ^g`, for `τ ∈ 𝔖_g`. -/
theorem norm_normalizedTheta_add_lattice {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (z : Fin g → ℂ) (m n : Fin g → ℤ) :
    ‖normalizedTheta τ (z + (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ)))‖ =
      ‖normalizedTheta τ z‖ := by
  rw [normalizedTheta_add_lattice hτ, norm_mul, norm_exp]
  have : (-2 * π * I * ((fun i ↦ (m i : ℂ)) ⬝ᵥ (ofReal ∘ coordQ τ z))).re = 0 := by
    simp [dotProduct, mul_re, re_sum, im_sum]
  rw [this, Real.exp_zero, mul_one]

/-! ### The Appell–Humbert data and the theta function `ϑ_τ` -/

/-- **The Hermitian form of the Appell–Humbert data** `H(z, z') = ᵗz̄ y⁻¹ z'` on `ℂ^g`, with
`y = Im τ`. The formula is defined for every matrix `τ`; for `τ ∈ 𝔖_g` it is the Hermitian form of
the Appell–Humbert data, while for other `τ` it need not be Hermitian.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, §8, p. 396. -/
noncomputable def appellHumbertForm (τ : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ) : ℂ :=
  star z ⬝ᵥ ((τ.map im)⁻¹.map ofReal) *ᵥ z'

/-- **The semicharacter of the Appell–Humbert data** `χ(τ m + n) = (-1)^{ᵗm n}`, as a function of
`m, n ∈ ℤ^g`. It is not a group character: in genus one it is `1` on `(1, 0)` and `(0, 1)` but `-1`
on their sum.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, §8, p. 396. -/
noncomputable def appellHumbertChar (m n : Fin g → ℤ) : ℂ :=
  (-1) ^ (m ⬝ᵥ n)

/-- **The theta function `ϑ_τ`** `ϑ_τ(z) = F_τ(z) exp(π/2 ᵗz y⁻¹ z - iπ ᵗp τ p)`, with
`y = Im τ` and `p = Siegel.coordP τ z`; for `τ ∈ 𝔖_g`, `z = τ p + q` with `q = Siegel.coordQ τ z`.
The formula is defined for every matrix `τ`.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, Lemme 8.2 (2), p. 396. -/
noncomputable def appellHumbertTheta (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  normalizedTheta τ z * cexp (π / 2 * (z ⬝ᵥ ((τ.map im)⁻¹.map ofReal) *ᵥ z) -
    π * I * ((ofReal ∘ coordP τ z) ⬝ᵥ τ *ᵥ (ofReal ∘ coordP τ z)))

/-- For a vector `v`, `ᵗv z = ᵗv τ p + ᵗv q`, with `z = τ p + q`. -/
private theorem dotProduct_eq_coord {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (v z : Fin g → ℂ) :
    v ⬝ᵥ z = v ⬝ᵥ τ *ᵥ (ofReal ∘ coordP τ z) + v ⬝ᵥ (ofReal ∘ coordQ τ z) := by
  rw [← dotProduct_add, mulVec_coordP_add_coordQ hτ]

private theorem dotProduct_mulVec_mulVec (A B : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℂ) :
    (A *ᵥ u) ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ (Aᵀ * B) *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec]

/-- For `τ ∈ 𝔖_g`, `H(w, w') = ᵗw y⁻¹ w' - 2i ᵗp w'`, with `w = τ p + q`. -/
theorem appellHumbertForm_eq {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (w w' : Fin g → ℂ) :
    appellHumbertForm τ w w' =
      w ⬝ᵥ ((τ.map im)⁻¹.map ofReal) *ᵥ w' - 2 * I * ((ofReal ∘ coordP τ w) ⬝ᵥ w') := by
  have hstar : star w = w - (2 * I) • (ofReal ∘ (im ∘ w)) := by
    ext i
    apply Complex.ext <;> simp
    ring
  have him : ofReal ∘ (im ∘ w) = ((τ.map im).map ofReal) *ᵥ (ofReal ∘ coordP τ w) := by
    have h : im ∘ w = (τ.map im) *ᵥ coordP τ w := by
      rw [coordP, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_im hτ), one_mulVec]
    ext i
    rw [h]
    exact RingHom.map_mulVec ofRealHom _ _ i
  have hmul : ((τ.map im).map ofReal)ᵀ * (τ.map im)⁻¹.map ofReal = 1 := by
    rw [((hτ.1.map im).map ofReal).eq]
    change (τ.map im).map ofRealHom * (τ.map im)⁻¹.map ofRealHom = 1
    rw [← Matrix.map_mul, mul_nonsing_inv _ (isUnit_det_im hτ)]
    simp
  rw [appellHumbertForm, hstar, sub_dotProduct, smul_dotProduct, him, dotProduct_mulVec_mulVec,
    hmul, one_mulVec, smul_eq_mul]

/-- `H(z, z)` is real, for `τ ∈ 𝔖_g`. -/
theorem im_appellHumbertForm_self {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (z : Fin g → ℂ) : (appellHumbertForm τ z z).im = 0 := by
  have hH : ((τ.map im)⁻¹.map ofReal).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    have := congrFun (congrFun ((hτ.1.map im).inv.eq) i) j
    simp only [transpose_apply] at this
    simp [this]
  exact Matrix.IsHermitian.im_star_dotProduct_mulVec_self hH z

/-- With `z = τ p + q`: `π/2 ᵗz y⁻¹ z - iπ ᵗp τ p = π/2 H(z, z) + iπ ᵗp q`, for `τ ∈ 𝔖_g`.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Lemme 8.2 (3), p. 397. -/
theorem exponent_appellHumbertTheta_eq {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (z : Fin g → ℂ) :
    π / 2 * (z ⬝ᵥ ((τ.map im)⁻¹.map ofReal) *ᵥ z) -
        π * I * ((ofReal ∘ coordP τ z) ⬝ᵥ τ *ᵥ (ofReal ∘ coordP τ z)) =
      π / 2 * appellHumbertForm τ z z +
        π * I * ((ofReal ∘ coordP τ z) ⬝ᵥ (ofReal ∘ coordQ τ z)) := by
  rw [appellHumbertForm_eq hτ, dotProduct_eq_coord hτ (ofReal ∘ coordP τ z) z]
  ring

/-- **The absolute value of `ϑ_τ`**: for `τ ∈ 𝔖_g` and `z ∈ ℂ^g`,
`|ϑ_τ(z)| = |F_τ(z)| exp(π/2 H(z, z))` (`H(z, z)` is real, `Siegel.im_appellHumbertForm_self`).

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, Lemme 8.2 (3) and its proof, pp. 396–397. -/
theorem norm_appellHumbertTheta {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (z : Fin g → ℂ) :
    ‖appellHumbertTheta τ z‖ =
      ‖normalizedTheta τ z‖ * Real.exp (π / 2 * (appellHumbertForm τ z z).re) := by
  rw [appellHumbertTheta, norm_mul, norm_exp, exponent_appellHumbertTheta_eq hτ]
  have hr : (ofReal ∘ coordP τ z) ⬝ᵥ (ofReal ∘ coordQ τ z) =
      ((coordP τ z ⬝ᵥ coordQ τ z : ℝ) : ℂ) := by
    simp [dotProduct]
  rw [hr]
  congr 2
  simp [mul_re]

/-- **`ϑ_τ` through the Riemann theta function**: for `τ ∈ 𝔖_g`,
`ϑ_τ(z) = det(2y)^{1/4} exp(π/2 ᵗz y⁻¹ z) θ(τ, z)`.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Lemme 8.2, p. 397. -/
theorem appellHumbertTheta_eq {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (z : Fin g → ℂ) :
    appellHumbertTheta τ z = (((2 : ℝ) • τ.map im).det ^ (1 / 4 : ℝ) : ℝ) *
      cexp (π / 2 * (z ⬝ᵥ ((τ.map im)⁻¹.map ofReal) *ᵥ z)) * riemannTheta z τ := by
  rw [appellHumbertTheta, normalizedTheta_eq hτ,
    show ∀ a b c d : ℂ, a * b * c * d = a * (b * d) * c from fun _ _ _ _ ↦ by ring,
    ← Complex.exp_add, add_sub_cancel]

/-- **`ϑ_τ` is holomorphic** on `ℂ^g`, for `τ ∈ 𝔖_g`.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Lemme 8.2, p. 397. -/
theorem differentiable_appellHumbertTheta {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) : Differentiable ℂ (appellHumbertTheta τ) := by
  have hq : Differentiable ℂ fun z : Fin g → ℂ ↦ z ⬝ᵥ ((τ.map im)⁻¹.map ofReal) *ᵥ z := by
    simp only [dotProduct, mulVec]
    fun_prop
  have h : appellHumbertTheta τ = fun z ↦ (((2 : ℝ) • τ.map im).det ^ (1 / 4 : ℝ) : ℝ) *
      cexp (π / 2 * (z ⬝ᵥ ((τ.map im)⁻¹.map ofReal) *ᵥ z)) * riemannTheta z τ :=
    funext (appellHumbertTheta_eq hτ)
  rw [h]
  exact ((differentiable_const _).mul (hq.const_mul _).cexp).mul (differentiable_riemannTheta hτ)

/-- `χ(τ m + n) = (-1)^{ᵗm n} = exp(iπ ᵗm n)`. -/
theorem appellHumbertChar_eq_exp (m n : Fin g → ℤ) :
    appellHumbertChar m n = cexp (π * I * ((fun i ↦ (m i : ℂ)) ⬝ᵥ (fun i ↦ (n i : ℂ)))) := by
  rw [appellHumbertChar, ← exp_pi_mul_I, ← exp_int_mul]
  congr 1
  push_cast [dotProduct]
  ring

/-- **The functional equation of `ϑ_τ`**: for `τ ∈ 𝔖_g`, `z ∈ ℂ^g` and `ω = τ m + n` with
`m, n ∈ ℤ^g`, `ϑ_τ(z + ω) = ϑ_τ(z) χ(ω) exp(π H(ω, z) + π/2 H(ω, ω))`. This proves the
transformation law for the Appell–Humbert data `(H, χ)`; holomorphy is proved separately in
`Siegel.differentiable_appellHumbertTheta`.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, Lemme 8.2 (2) and its proof, pp. 396–397. -/
theorem appellHumbertTheta_add_lattice {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (z : Fin g → ℂ) (m n : Fin g → ℤ) :
    appellHumbertTheta τ (z + (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ))) =
      appellHumbertTheta τ z * appellHumbertChar m n *
        cexp (π * appellHumbertForm τ (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ)) z +
          π / 2 * appellHumbertForm τ (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ))
            (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ))) := by
  obtain ⟨hp, -⟩ := coordP_coordQ_add_lattice hτ z m n
  have e1 : ofReal ∘ (coordP τ z + fun i ↦ (m i : ℝ)) =
      ofReal ∘ coordP τ z + fun i ↦ (m i : ℂ) := by
    ext i; simp
  have e2 : (ofReal ∘ fun i ↦ (m i : ℝ)) = fun i ↦ (m i : ℂ) := by
    ext i; simp
  rw [appellHumbertTheta, appellHumbertTheta, normalizedTheta_add_lattice hτ, ← hp, e1,
    appellHumbertForm_eq hτ, appellHumbertForm_eq hτ, coordP_lattice hτ, e2,
    appellHumbertChar_eq_exp]
  have hF : ∀ F a b c d e : ℂ, a * b = c * d * e → F * a * b = F * c * d * e :=
    fun F a b c d e h ↦ by rw [mul_assoc F, h]; ring
  apply hF
  simp only [← Complex.exp_add]
  congr 1
  set Y := (τ.map im)⁻¹.map ofReal with hY
  set P := ofReal ∘ coordP τ z with hP
  set M : Fin g → ℂ := fun i ↦ (m i : ℂ) with hM
  set N : Fin g → ℂ := fun i ↦ (n i : ℂ) with hN
  set ω := τ *ᵥ M + N with hω
  have hsymY : ∀ u v : Fin g → ℂ, u ⬝ᵥ Y *ᵥ v = v ⬝ᵥ Y *ᵥ u := fun u v ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, ((hτ.1.map im).inv.map ofReal).eq,
      dotProduct_comm]
  have hsymτ : ∀ u v : Fin g → ℂ, u ⬝ᵥ τ *ᵥ v = v ⬝ᵥ τ *ᵥ u := fun u v ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.1.eq, dotProduct_comm]
  have hMω : M ⬝ᵥ ω = M ⬝ᵥ τ *ᵥ M + M ⬝ᵥ N := by
    rw [hω, dotProduct_add]
  have hMz := dotProduct_eq_coord hτ M z
  rw [← hP] at hMz
  simp only [add_dotProduct, dotProduct_add, mulVec_add]
  rw [hsymY z ω, hsymτ P M, hMz, hMω]
  ring

/-! ### The `L²` normalization -/

/-- **The Gaussian integral of a positive definite form**: for a positive definite real symmetric
`g × g` matrix `y`, `∫_{ℝ^g} exp(-2π ᵗp y p) dp = det(2y)^{-1/2}`. -/
theorem _root_.Matrix.PosDef.integral_exp_neg_two_pi_dotProduct_mulVec
    {y : Matrix (Fin g) (Fin g) ℝ} (hy : y.PosDef) :
    ∫ p : Fin g → ℝ, Real.exp (-2 * π * (p ⬝ᵥ y *ᵥ p)) =
      (((2 : ℝ) • y).det ^ (1 / 2 : ℝ))⁻¹ := by
  classical
  have hA := hy.isHermitian
  set U : Matrix (Fin g) (Fin g) ℝ := (hA.eigenvectorUnitary : Matrix (Fin g) (Fin g) ℝ)
    with hU
  set ev := hA.eigenvalues with hev
  have hUU : U * Uᵀ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    simpa [hU, Matrix.star_eq_conjTranspose] using this
  have hspec : y = U * diagonal ev * Uᵀ := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [RCLike.ofReal_real_eq_id, Matrix.star_eq_conjTranspose] using this
  have hquad : ∀ p, p ⬝ᵥ y *ᵥ p = ∑ i, ev i * (Uᵀ *ᵥ p) i ^ 2 := by
    intro p
    rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdetU : |(Uᵀ).det| = 1 := by
    have h := congrArg det hUU
    rw [det_mul, det_one, det_transpose] at h
    rw [det_transpose]
    rcases mul_self_eq_one_iff.mp h with h1 | h1 <;> simp [h1]
  have hmap : Measure.map (toLin' Uᵀ) (volume : Measure (Fin g → ℝ)) = volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by
      intro h0; rw [h0, abs_zero] at hdetU; exact zero_ne_one hdetU)]
    rw [abs_inv, hdetU, inv_one, ENNReal.ofReal_one, one_smul]
  set h : (Fin g → ℝ) → ℝ := fun x ↦ Real.exp (-2 * π * ∑ i, ev i * x i ^ 2) with hh
  have hcont : Continuous h := by
    rw [hh]; fun_prop
  calc ∫ p : Fin g → ℝ, Real.exp (-2 * π * (p ⬝ᵥ y *ᵥ p))
        = ∫ p : Fin g → ℝ, h (toLin' Uᵀ p) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
          simp only [hh, hquad, toLin'_apply]
    _ = ∫ x, h x ∂(Measure.map (toLin' Uᵀ) volume) :=
          (integral_map (toLin' Uᵀ).continuous_of_finiteDimensional.measurable.aemeasurable
            hcont.aestronglyMeasurable).symm
    _ = ∫ x : Fin g → ℝ, ∏ i, Real.exp (-(2 * π * ev i) * x i ^ 2) := by
          rw [hmap]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          simp only [hh, Finset.mul_sum, ← Real.exp_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = ∏ i, ∫ t : ℝ, Real.exp (-(2 * π * ev i) * t ^ 2) := by
          rw [volume_pi]
          exact integral_fintype_prod_eq_prod (fun i t ↦ Real.exp (-(2 * π * ev i) * t ^ 2))
    _ = ∏ i, ((2 * ev i) ^ (1 / 2 : ℝ))⁻¹ := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hpos : 0 < ev i := hy.eigenvalues_pos i
          rw [integral_gaussian, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
          congr 1
          field_simp
    _ = (((2 : ℝ) • y).det ^ (1 / 2 : ℝ))⁻¹ := by
          rw [Finset.prod_inv_distrib, Real.finsetProd_rpow _ _
            (fun i _ ↦ by have := hy.eigenvalues_pos i; positivity)]
          congr 2
          rw [det_smul, hA.det_eq_prod_eigenvalues, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          simp [hev]

/-- `∫_0^1 exp(2iπ k t) dt = δ_{k, 0}` for `k ∈ ℤ`. -/
private theorem integral_Ico_cexp_two_pi_I_mul (k : ℤ) :
    ∫ t in Set.Ico (0 : ℝ) 1, cexp (2 * π * I * ((k : ℂ) * (t : ℂ))) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hc : (2 * π * I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      simp [Real.pi_ne_zero, I_ne_zero, this]
    rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [← mul_assoc]
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (2 * π * I * k * ((1 : ℝ) : ℂ)) = 1 := by
      rw [ofReal_one, mul_one, show (2 * π * I * k : ℂ) = k * (2 * π * I) by ring,
        exp_int_mul_two_pi_mul_I]
    rw [h1]
    simp

/-- **Orthogonality of characters on the torus**: `∫_{[0, 1)^g} exp(2iπ ᵗk q) dq = δ_{k, 0}` for
`k ∈ ℤ^g`. -/
private theorem integral_pi_Ico_cexp_two_pi_I_dotProduct (k : Fin g → ℤ) :
    ∫ q in Set.univ.pi (fun _ ↦ Set.Ico (0 : ℝ) 1),
      cexp (2 * π * I * ((fun i ↦ (k i : ℂ)) ⬝ᵥ (ofReal ∘ q))) = if k = 0 then 1 else 0 := by
  rw [volume_pi, Measure.restrict_pi_pi]
  simp_rw [dotProduct, Finset.mul_sum, Complex.exp_sum, Function.comp_apply]
  rw [integral_fintype_prod_eq_prod (fun i (t : ℝ) ↦ cexp (2 * π * I * ((k i : ℂ) * (t : ℂ))))]
  simp_rw [integral_Ico_cexp_two_pi_I_mul]
  split_ifs with hk
  · simp [hk]
  · obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- `n ↦ -n` from `ℤ^g` to the lattice spanned by the standard basis of `ℝ^g`. -/
private noncomputable def latticeEquiv :
    (Fin g → ℤ) ≃ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin g))) :=
  Equiv.ofBijective
    (fun n ↦ ⟨fun i ↦ -(n i : ℝ),
      (Module.Basis.mem_span_iff_repr_mem ℤ (Pi.basisFun ℝ (Fin g)) _).mpr
        fun i ↦ ⟨-n i, by simp⟩⟩)
    ⟨fun n n' h ↦ by
      funext i
      have := congrFun (congrArg Subtype.val h) i
      simpa using this,
     fun γ ↦ by
      have hγ := (Module.Basis.mem_span_iff_repr_mem ℤ (Pi.basisFun ℝ (Fin g)) _).mp γ.2
      choose k hk using hγ
      refine ⟨fun i ↦ -k i, Subtype.ext (funext fun i ↦ ?_)⟩
      have := hk i
      simp only [Pi.basisFun_repr, algebraMap_int_eq, eq_intCast] at this
      simp [this]⟩

private theorem coe_latticeEquiv (n : Fin g → ℤ) :
    ((latticeEquiv n : Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin g)))) : Fin g → ℝ) =
      fun i ↦ -(n i : ℝ) :=
  rfl

/-- **Unfolding over the unit cube**: for a continuous `f ≥ 0` on `ℝ^g` whose translates by `ℤ^g`
are summable at every point, `∫_{[0, 1)^g} ∑_{n ∈ ℤ^g} f(x + n) dx = ∫_{ℝ^g} f`. -/
private theorem integral_pi_Ico_tsum {f : (Fin g → ℝ) → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (hs : ∀ x, Summable fun n : Fin g → ℤ ↦ f (x + fun i ↦ (n i : ℝ))) :
    ∫ x in Set.univ.pi (fun _ ↦ Set.Ico (0 : ℝ) 1),
      ∑' n : Fin g → ℤ, f (x + fun i ↦ (n i : ℝ)) = ∫ x, f x := by
  have : VAddInvariantMeasure (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin g))))
      (Fin g → ℝ) volume :=
    ⟨fun c s _ ↦ measure_preimage_add volume (c : Fin g → ℝ) s⟩
  have hfd := ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin g)) volume
  rw [ZSpan.fundamentalDomain_pi_basisFun] at hfd
  have hmeas : ∀ n : Fin g → ℤ, Measurable fun x ↦ f (x + fun i ↦ (n i : ℝ)) := fun n ↦
    (hf.comp (continuous_id.add continuous_const)).measurable
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ tsum_nonneg
      fun n ↦ hf0 _) (Measurable.tsum hmeas).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
      hf.aestronglyMeasurable]
  congr 1
  rw [hfd.lintegral_eq_tsum', ← lintegral_tsum (f := fun (γ : Submodule.span ℤ
    (Set.range (Pi.basisFun ℝ (Fin g)))) x ↦ ENNReal.ofReal (f (-γ +ᵥ x))) fun γ ↦
    (ENNReal.measurable_ofReal.comp
      (hf.measurable.comp (measurable_const_vadd _))).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf0 _) (hs x), ← latticeEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  congr 2
  ext i
  simp [coe_latticeEquiv, Submodule.vadd_def, add_comm]

private theorem volume_real_pi_Ico :
    volume.real (Set.univ.pi fun _ : Fin g ↦ Set.Ico (0 : ℝ) 1) = 1 := by
  rw [Measure.real, volume_pi_pi]
  simp

/-- Continuous functions are integrable on `[0, 1)^g`. -/
private theorem integrableOn_pi_Ico {f : (Fin g → ℝ) → ℂ} (hf : Continuous f) :
    IntegrableOn f (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) :=
  (hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)

/-- `|exp(iπ ᵗ(n + p) τ (n + p) + 2iπ ᵗn q)| = exp(-π ᵗ(p + n) y (p + n))`, with `y = Im τ`. -/
theorem norm_normalizedThetaTerm (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℝ)
    (n : Fin g → ℤ) :
    ‖normalizedThetaTerm τ p q n‖ = Real.exp (-π * ((p + fun i ↦ (n i : ℝ)) ⬝ᵥ (τ.map im) *ᵥ
      (p + fun i ↦ (n i : ℝ)))) := by
  rw [normalizedThetaTerm, norm_exp]
  congr 1
  have h : (fun i ↦ (n i : ℝ) + p i) = p + fun i ↦ (n i : ℝ) := by
    ext i; simp [add_comm]
  rw [h]
  have hr : (ofReal ∘ fun i ↦ (n i : ℝ)) ⬝ᵥ (ofReal ∘ q) =
      ((∑ i, (n i : ℝ) * q i : ℝ) : ℂ) := by
    simp [dotProduct]
  rw [hr, add_re]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  have him : ((ofReal ∘ (p + fun i ↦ (n i : ℝ))) ⬝ᵥ τ *ᵥ (ofReal ∘ (p + fun i ↦ (n i : ℝ)))).im =
      (p + fun i ↦ (n i : ℝ)) ⬝ᵥ (τ.map im) *ᵥ (p + fun i ↦ (n i : ℝ)) :=
    Javanpeykar.im_dotProduct_mulVec_ofReal τ _
  rw [him]
  ring

/-- The term of index `n` of `F_τ(τ p + q)` is its value at `q = 0` times `exp(2iπ ᵗn q)`. -/
private theorem normalizedThetaTerm_eq_mul (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℝ)
    (n : Fin g → ℤ) :
    normalizedThetaTerm τ p q n =
      normalizedThetaTerm τ p 0 n * cexp (2 * π * I * ((∑ i, (n i : ℝ) * q i : ℝ) : ℂ)) := by
  rw [normalizedThetaTerm, normalizedThetaTerm, ← Complex.exp_add]
  congr 1
  simp [dotProduct]

/-- `|exp(iπ ᵗ(n + p) τ (n + p) + 2iπ ᵗn q)|² = exp(-2π ᵗ(p + n) y (p + n))`, with `y = Im τ`. -/
theorem norm_sq_normalizedThetaTerm (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℝ)
    (n : Fin g → ℤ) :
    ‖normalizedThetaTerm τ p q n‖ ^ 2 = Real.exp (-2 * π * ((p + fun i ↦ (n i : ℝ)) ⬝ᵥ
      (τ.map im) *ᵥ (p + fun i ↦ (n i : ℝ)))) := by
  rw [norm_normalizedThetaTerm, sq, ← Real.exp_add]
  ring_nf

/-- **Integrating `|F_τ|²` in `q`**: for `τ ∈ 𝔖_g` and `p ∈ ℝ^g`,
`∫_{[0, 1)^g} |F_τ(τ p + q)|² dq = det(2y)^{1/2} ∑_{n ∈ ℤ^g} exp(-2π ᵗ(p + n) y (p + n))`, with
`y = Im τ`, by orthogonality of the characters `q ↦ exp(2iπ ᵗk q)` on `[0, 1)^g`.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Lemme 8.2 (1), p. 396. -/
theorem integral_pi_Ico_norm_sq_normalizedTheta {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (p : Fin g → ℝ) :
    ∫ q in Set.univ.pi (fun _ ↦ Set.Ico (0 : ℝ) 1),
        ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q)‖ ^ 2 =
      (((2 : ℝ) • τ.map im).det ^ (1 / 4 : ℝ)) ^ 2 * ∑' n : Fin g → ℤ,
        Real.exp (-2 * π * ((p + fun i ↦ (n i : ℝ)) ⬝ᵥ (τ.map im) *ᵥ
          (p + fun i ↦ (n i : ℝ)))) := by
  set c : ℝ := ((2 : ℝ) • τ.map im).det ^ (1 / 4 : ℝ) with hc
  set a : (Fin g → ℤ) → ℂ := fun n ↦ normalizedThetaTerm τ p 0 n with ha_def
  set E : (Fin g → ℤ) → (Fin g → ℝ) → ℂ :=
    fun k q ↦ cexp (2 * π * I * ((∑ i, (k i : ℝ) * q i : ℝ) : ℂ)) with hE
  have ha : Summable fun n ↦ ‖a n‖ := summable_norm_normalizedThetaTerm hτ p 0
  have hnormE : ∀ k q, ‖E k q‖ = 1 := fun k q ↦ by
    rw [hE, norm_exp]
    simp [mul_re]
  have hconjE : ∀ k q, starRingEnd ℂ (E k q) = E (-k) q := fun k q ↦ by
    rw [hE, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, conj_ofReal, conj_I, map_ofNat]
    push_cast
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  have hEmul : ∀ k l q, E k q * E l q = E (k + l) q := fun k l q ↦ by
    rw [hE, ← Complex.exp_add]
    congr 1
    push_cast
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Int.cast_add]
    ring
  have hcontE : ∀ k, Continuous (E k) := fun k ↦ by
    rw [hE]; fun_prop
  -- The pointwise expansion of `|F|²` as a double series.
  have hF : ∀ q : Fin g → ℝ,
      ((‖normalizedTheta τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q)‖ ^ 2 : ℝ) : ℂ) =
        (c : ℂ) ^ 2 * ∑' nm : (Fin g → ℤ) × (Fin g → ℤ),
          a nm.1 * starRingEnd ℂ (a nm.2) * E (nm.1 - nm.2) q := by
    intro q
    rw [ofReal_pow, ← mul_conj', normalizedTheta_mulVec_add hτ, ← hc]
    have hS : Summable fun n ↦ ‖normalizedThetaTerm τ p q n‖ :=
      summable_norm_normalizedThetaTerm hτ p q
    rw [map_mul, conj_ofReal, conj_tsum, mul_mul_mul_comm, ← pow_two,
      tsum_mul_tsum_of_summable_norm hS (by simpa using hS)]
    refine congrArg (fun x ↦ (c : ℂ) ^ 2 * x) (tsum_congr fun nm ↦ ?_)
    rw [normalizedThetaTerm_eq_mul τ p q nm.1, normalizedThetaTerm_eq_mul τ p q nm.2, map_mul]
    have h1 : cexp (2 * π * I * ((∑ i, (nm.1 i : ℝ) * q i : ℝ) : ℂ)) = E nm.1 q := rfl
    have h2 : cexp (2 * π * I * ((∑ i, (nm.2 i : ℝ) * q i : ℝ) : ℂ)) = E nm.2 q := rfl
    rw [h1, h2, hconjE, sub_eq_add_neg, ← hEmul]
    ring
  have hint : ∀ nm : (Fin g → ℤ) × (Fin g → ℤ), Integrable
      (fun q ↦ a nm.1 * starRingEnd ℂ (a nm.2) * E (nm.1 - nm.2) q)
      (volume.restrict (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1)) :=
    fun nm ↦ integrableOn_pi_Ico (continuous_const.mul (hcontE _))
  have hnormint : ∀ nm : (Fin g → ℤ) × (Fin g → ℤ),
      ∫ q in Set.univ.pi (fun _ ↦ Set.Ico (0 : ℝ) 1),
        ‖a nm.1 * starRingEnd ℂ (a nm.2) * E (nm.1 - nm.2) q‖ = ‖a nm.1‖ * ‖a nm.2‖ := by
    intro nm
    simp_rw [norm_mul, hnormE, mul_one, RCLike.norm_conj]
    rw [setIntegral_const, volume_real_pi_Ico, one_smul]
  have hsum : Summable fun nm : (Fin g → ℤ) × (Fin g → ℤ) ↦
      ∫ q in Set.univ.pi (fun _ ↦ Set.Ico (0 : ℝ) 1),
        ‖a nm.1 * starRingEnd ℂ (a nm.2) * E (nm.1 - nm.2) q‖ := by
    simp_rw [hnormint]
    simpa [norm_mul] using ha.mul_norm ha
  have hEint : ∀ k, ∫ q in Set.univ.pi (fun _ ↦ Set.Ico (0 : ℝ) 1), E k q =
      if k = 0 then 1 else 0 := by
    intro k
    rw [← integral_pi_Ico_cexp_two_pi_I_dotProduct k]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    simp [hE, dotProduct]
  have hdiag : ∑' nm : (Fin g → ℤ) × (Fin g → ℤ),
      a nm.1 * starRingEnd ℂ (a nm.2) * (if nm.1 - nm.2 = 0 then 1 else 0) =
        ∑' n, a n * starRingEnd ℂ (a n) := by
    rw [← Function.Injective.tsum_eq (g := fun n : Fin g → ℤ ↦ (n, n))
      (fun n n' h ↦ congrArg Prod.fst h)]
    · simp
    · intro nm hnm
      refine ⟨nm.1, Prod.ext rfl ?_⟩
      by_contra h
      apply hnm
      have : nm.1 - nm.2 ≠ 0 := sub_ne_zero.mpr h
      simp [this]
  have hsq : ∀ n, ‖a n‖ ^ 2 = _ := fun n ↦ norm_sq_normalizedThetaTerm τ p 0 n
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hF]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [integral_const_mul, hEint]
  rw [hdiag]
  simp_rw [mul_conj', ← ofReal_pow, hsq]
  push_cast
  rfl

/-- **The `L²` normalization of `F_τ`**: for `τ ∈ 𝔖_g`,
`∫_{[0, 1)^g × [0, 1)^g} |F_τ(τ p + q)|² dp dq = 1`, the cube `[0, 1)^g` standing for the torus
`ℝ^g / ℤ^g`. The proof integrates in `q` (`Siegel.integral_pi_Ico_norm_sq_normalizedTheta`),
unfolds the sum over `ℤ^g` into an integral over `ℝ^g`, and uses
`∫_{ℝ^g} exp(-2π ᵗp y p) dp = det(2y)^{-1/2}`.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, Lemme 8.2 (1) and its proof, p. 396. -/
theorem integral_norm_sq_normalizedTheta {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) :
    ∫ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
      ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ ^ 2 = 1 := by
  have hcont : Continuous fun pq : (Fin g → ℝ) × (Fin g → ℝ) ↦
      ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ ^ 2 :=
    (continuous_normalizedTheta_mulVec_add hτ).norm.pow 2
  have hcube : Set.univ.pi (fun _ : Fin g ↦ Set.Ico (0 : ℝ) 1) ⊆
      Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 :=
    Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self
  have hint : IntegrableOn (fun pq : (Fin g → ℝ) × (Fin g → ℝ) ↦
      ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ ^ 2)
      ((Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1))
      (volume.prod volume) :=
    (hcont.continuousOn.integrableOn_compact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))).mono_set (Set.prod_mono hcube hcube)
  set y := τ.map im with hy
  have hf : Continuous fun p : Fin g → ℝ ↦ Real.exp (-2 * π * (p ⬝ᵥ y *ᵥ p)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))
  have hs : ∀ x : Fin g → ℝ, Summable fun n : Fin g → ℤ ↦
      Real.exp (-2 * π * ((x + fun i ↦ (n i : ℝ)) ⬝ᵥ y *ᵥ (x + fun i ↦ (n i : ℝ)))) := by
    intro x
    refine (summable_norm_normalizedThetaTerm hτ x 0).of_nonneg_of_le
      (fun n ↦ (Real.exp_pos _).le) fun n ↦ ?_
    rw [← norm_sq_normalizedThetaTerm τ x 0 n, sq]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_normalizedThetaTerm, Real.exp_le_one_iff]
    have := hτ.2.posSemidef.dotProduct_mulVec_nonneg (x + fun i ↦ (n i : ℝ))
    simp only [star_trivial] at this
    nlinarith [Real.pi_pos]
  have hdet : 0 < ((2 : ℝ) • y).det := by
    rw [det_smul]
    exact mul_pos (pow_pos two_pos _) hτ.2.det_pos
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp_rw [integral_pi_Ico_norm_sq_normalizedTheta hτ]
  rw [integral_const_mul, integral_pi_Ico_tsum hf (fun _ ↦ (Real.exp_pos _).le) hs,
    hτ.2.integral_exp_neg_two_pi_dotProduct_mulVec, ← Real.rpow_natCast,
    ← Real.rpow_mul hdet.le]
  rw [show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num]
  exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hdet _).ne'

/-! ### The norm of the theta function and its `L²` normalization -/

/-- For `τ ∈ 𝔖_g`, `Im z = y p`, with `y = Im τ` and `p = Siegel.coordP τ z`. -/
private theorem im_comp_eq_mulVec_coordP {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (z : Fin g → ℂ) : im ∘ z = (τ.map im) *ᵥ coordP τ z := by
  rw [coordP, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_im hτ), one_mulVec]

/-- **The norm of the theta function through the normalized theta function**: for `τ ∈ 𝔖_g` and
`z ∈ ℂ^g`, `‖θ‖(τ, z) = 2^{-g/4} |F_τ(z)|`. With `y = Im τ` and `z = τ p + q`, `Im z = y p`, so
`exp(-π ᵗ(Im z) y⁻¹ (Im z)) = exp(-π ᵗp y p) = |exp(iπ ᵗp τ p)|`, and `det(2y) = 2^g det y`.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, §2.1, p. 5 (the norm `‖θ‖`); É. Gaudron and G. Rémond,
*Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math. Helv. 89 (2014), 343–403,
§8, p. 395 (the function `F_τ`). -/
theorem thetaNorm_eq_two_rpow_mul_norm_normalizedTheta {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (z : Fin g → ℂ) :
    thetaNorm τ z = (2 : ℝ) ^ (-(g : ℝ) / 4) * ‖normalizedTheta τ z‖ := by
  have hY : 0 < (τ.map im).det := hτ.2.det_pos
  have hquad : (im ∘ z) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (im ∘ z) =
      coordP τ z ⬝ᵥ (τ.map im) *ᵥ coordP τ z := by
    rw [im_comp_eq_mulVec_coordP hτ, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_im hτ),
      one_mulVec, dotProduct_comm]
  have hexp : ‖cexp (π * I * ((ofReal ∘ coordP τ z) ⬝ᵥ τ *ᵥ (ofReal ∘ coordP τ z)))‖ =
      Real.exp (-π * (coordP τ z ⬝ᵥ (τ.map im) *ᵥ coordP τ z)) := by
    have him : ((ofReal ∘ coordP τ z) ⬝ᵥ τ *ᵥ (ofReal ∘ coordP τ z)).im =
        coordP τ z ⬝ᵥ (τ.map im) *ᵥ coordP τ z :=
      Javanpeykar.im_dotProduct_mulVec_ofReal τ _
    rw [norm_exp, ← him]
    congr 1
    simp [mul_re, mul_im]
  have hdet : ((2 : ℝ) • τ.map im).det ^ (1 / 4 : ℝ) =
      (2 : ℝ) ^ ((g : ℝ) / 4) * (τ.map im).det ^ (1 / 4 : ℝ) := by
    rw [det_smul, Fintype.card_fin, Real.mul_rpow (by positivity) hY.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 2
    ring
  have h2 : (2 : ℝ) ^ (-(g : ℝ) / 4) * (2 : ℝ) ^ ((g : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add two_pos, show -(g : ℝ) / 4 + (g : ℝ) / 4 = 0 by ring, Real.rpow_zero]
  rw [thetaNorm, normalizedTheta_eq hτ, hdet, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hY.le _)), hexp, hquad]
  linear_combination -((τ.map im).det ^ (1 / 4 : ℝ) *
    Real.exp (-π * (coordP τ z ⬝ᵥ (τ.map im) *ᵥ coordP τ z)) * ‖riemannTheta z τ‖) * h2

/-- **The square of the norm of the theta function**: for `τ ∈ 𝔖_g` and `z ∈ ℂ^g`,
`‖θ‖(τ, z)² = 2^{-g/2} |F_τ(z)|²`. Equivalently `2^{g/2} ‖θ‖²(τ, z) = |F_τ(z)|²`: the factor
`2^{g/2}` is the one with which F. Pazuki writes the archimedean contributions
`-½ log(2^{g/2} ∑_e ‖θ‖²(τ, rz + e))` of his Lemma 5.4.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, §2.1, p. 5 (the norm `‖θ‖`) and Lemma 5.4, p. 18;
É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
Helv. 89 (2014), 343–403, §8, p. 395 (the function `F_τ`). -/
theorem thetaNorm_sq_eq_two_rpow_mul_norm_sq_normalizedTheta {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (z : Fin g → ℂ) :
    thetaNorm τ z ^ 2 = (2 : ℝ) ^ (-(g : ℝ) / 2) * ‖normalizedTheta τ z‖ ^ 2 := by
  rw [thetaNorm_eq_two_rpow_mul_norm_normalizedTheta hτ, mul_pow,
    ← Real.rpow_mul_natCast (by norm_num)]
  congr 2
  push_cast
  ring

/-- **The `L²` normalization of the norm of the theta function**: for `τ ∈ 𝔖_g`,
`∫_{[0, 1)^g × [0, 1)^g} ‖θ‖(τ, τ p + q)² dp dq = 2^{-g/2}`, the cube `[0, 1)^g × [0, 1)^g`
standing for the torus `ℂ^g / (ℤ^g + τ ℤ^g)` with its Haar measure of total mass `1`, through
`(p, q) ↦ τ p + q`. This is the analytic content of the normalization in F. Pazuki's Lemma 5.4:
the `L²` metric of §3 uses the normalized Haar measure on `A_σ(ℂ) ≅ ℂ^g / (ℤ^g + τ ℤ^g)`, and the
function `z ↦ 2^{g/4} ‖θ‖(τ, z) = |F_τ(z)|` has `L²` norm `1`
(`Siegel.thetaNorm_sq_eq_two_rpow_mul_norm_sq_normalizedTheta` and
`Siegel.integral_norm_sq_normalizedTheta`).

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, §2.1, p. 5 (the norm `‖θ‖`), §3, p. 11 (the `L²` metric for
the normalized Haar measure) and Lemma 5.4, p. 18; É. Gaudron and G. Rémond, *Théorème des
périodes et degrés minimaux d'isogénies*, Comment. Math. Helv. 89 (2014), 343–403, Lemme 8.2 (1),
p. 396. -/
theorem integral_thetaNorm_sq_mulVec_add {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) :
    ∫ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
      thetaNorm τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2) ^ 2 = (2 : ℝ) ^ (-(g : ℝ) / 2) := by
  simp_rw [thetaNorm_sq_eq_two_rpow_mul_norm_sq_normalizedTheta hτ]
  rw [integral_const_mul, integral_norm_sq_normalizedTheta hτ, mul_one]

/-! ### The properties of the normalized theta function on Siegel's fundamental domain -/

/-- **Properties of the normalized theta function.** Let `τ` be a point of Siegel's fundamental
domain `𝔉_g`, `y = Im τ`, `Λ = ℤ^g + τ ℤ^g`, and `F_τ` the normalized theta function of `τ`. Let
`(H, χ)` be the Appell–Humbert data on `ℂ^g / Λ` given by `H(z, z') = ᵗz̄ y⁻¹ z'`
(`z, z' ∈ ℂ^g`) and `χ(τ m + n) = (-1)^{ᵗm n}` (`m, n ∈ ℤ^g`).

1. `∫_{(ℝ^g / ℤ^g)²} |F_τ(τ p + q)|² dp dq = 1`, the torus `(ℝ^g / ℤ^g)²` represented by the cube
   `[0, 1)^g × [0, 1)^g`.
2. The function `ϑ_τ : ℂ^g → ℂ` given, for `z = τ p + q` with `p, q ∈ ℝ^g`, by
   `ϑ_τ(z) = F_τ(z) exp(π/2 ᵗz y⁻¹ z - iπ ᵗp τ p)` is holomorphic and is a theta function for the
   Appell–Humbert data `(H, χ)`: for all `z ∈ ℂ^g` and `ω = τ m + n ∈ Λ`,
   `ϑ_τ(z + ω) = ϑ_τ(z) χ(ω) exp(π H(ω, z) + π/2 H(ω, ω))`.
3. `|ϑ_τ(z)| = |F_τ(z)| exp(π/2 H(z, z))` for every `z ∈ ℂ^g`, where `H(z, z)` is real.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, Lemme 8.2 and its proof, pp. 396–397, with the
Appell–Humbert data `(H_σ, χ_σ)` defined on p. 396. -/
theorem normalizedTheta_properties_of_mem_fundamentalDomain {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ fundamentalDomain g) :
    (∫ pq in (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1),
      ‖normalizedTheta τ (τ *ᵥ (ofReal ∘ pq.1) + ofReal ∘ pq.2)‖ ^ 2 = 1) ∧
    (∀ p q : Fin g → ℝ, appellHumbertTheta τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q) =
      normalizedTheta τ (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q) *
        cexp (π / 2 * ((τ *ᵥ (ofReal ∘ p) + ofReal ∘ q) ⬝ᵥ ((τ.map im)⁻¹.map ofReal) *ᵥ
            (τ *ᵥ (ofReal ∘ p) + ofReal ∘ q)) -
          π * I * ((ofReal ∘ p) ⬝ᵥ τ *ᵥ (ofReal ∘ p)))) ∧
    Differentiable ℂ (appellHumbertTheta τ) ∧
    (∀ (z : Fin g → ℂ) (m n : Fin g → ℤ),
      appellHumbertTheta τ (z + (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ))) =
        appellHumbertTheta τ z * appellHumbertChar m n *
          cexp (π * appellHumbertForm τ (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ)) z +
            π / 2 * appellHumbertForm τ (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ))
              (τ *ᵥ (fun i ↦ (m i : ℂ)) + fun i ↦ (n i : ℂ)))) ∧
    ∀ z : Fin g → ℂ, (appellHumbertForm τ z z).im = 0 ∧
      ‖appellHumbertTheta τ z‖ =
        ‖normalizedTheta τ z‖ * Real.exp (π / 2 * (appellHumbertForm τ z z).re) := by
  have hτ' : τ ∈ upperHalfSpace g := hτ.1
  refine ⟨integral_norm_sq_normalizedTheta hτ', fun p q ↦ ?_,
    differentiable_appellHumbertTheta hτ', appellHumbertTheta_add_lattice hτ',
    fun z ↦ ⟨im_appellHumbertForm_self hτ' z, norm_appellHumbertTheta hτ' z⟩⟩
  rw [appellHumbertTheta, coordP_mulVec_add hτ']

end Siegel
