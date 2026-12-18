/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.LConvolution
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Collision and entropy production at a phase-space slice -/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal NNReal

namespace StatisticalMechanics

local notation:max "E" d:max => EuclideanSpace ℝ (Fin d)
local notation:max "S" d:max => sphere (0 : E d) 1

/-- For finite nonnegative outgoing and incoming density products `a` and `b`, the factor
`(a-b) log(a/b)` is nonnegative before conversion to a nonnegative extended real.
The extension to zero products, including the case where both vanish, is derived here.

Source: [P. Gérard, *Solutions globales du problème de Cauchy pour l'équation de Boltzmann*
(Exp. 699, p. 262, (1.5); p. 264, §1.4(b))][gerard1988boltzmann]. -/
theorem boltzmannEntropyFactor_nonneg (a b : ℝ≥0) :
    0 ≤ (((a : ℝ≥0∞) : EReal) - ((b : ℝ≥0∞) : EReal)) * ENNReal.log ((a : ℝ≥0∞) / b) := by
  rcases le_or_gt (a : ℝ≥0∞) (b : ℝ≥0∞) with h | h
  · refine EReal.mul_nonneg_iff.mpr (.inr ⟨EReal.sub_nonpos.mpr ?_, ?_⟩)
    · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
    · exact ENNReal.log_le_zero_iff.mpr (ENNReal.div_le_of_le_mul (by simpa using h))
  · refine EReal.mul_nonneg ?_ (ENNReal.zero_le_log_iff.mpr ?_)
    · exact (EReal.sub_nonneg (.inl (EReal.coe_nnreal_ne_top a))
        (.inl (EReal.coe_ennreal_ne_bot _))).mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h.le)
    · exact (ENNReal.lt_div_iff_mul_lt (.inr ENNReal.one_ne_top)
        (.inl ENNReal.coe_ne_top) |>.mpr (by simpa using h)).le

open Classical in
/-- At any time `t ≥ 0` and position `x` in dimension `d ≥ 1`, compute the angular integral
`A`, gain, loss, signed collision operator and entropy production for a nonnegative density
with measurable velocity slice `F = f t x`. At fixed position the nonnegative measurable
kernel `q` depends only on relative speed and the absolute normal component of relative
velocity. Kernels independent of position are included. The proof arguments specify the
model's domain; evaluating the formulas does not use them. In particular, `d ≥ 1` retains
Gérard's dimension convention even though the integrals can be written without it.

Integrate `q` over the unit sphere with surface measure to obtain `A`. For velocities `v,u`
and unit normal `ω`, transfer `p = ⟨v - u, ω⟩ ω` from `v` to `u`. Put `a = F(v-p) F(u+p)` and
`b = F(v) F(u)`. Gain and loss integrate `q(x,v-u,ω)` times `a` and `b`, respectively, against
Lebesgue measure in `u` and surface measure in `ω`. If either term is finite almost everywhere
in velocity, return their signed difference in `EReal`, understood up to a null set; otherwise
return `none`. Extended subtraction at two infinities is immaterial in the former case.

The result is the tuple `(A, gain, loss, collision, entropy)`. Entropy production integrates
`q` times `(a-b) log(a/b)` with the same measures and a factor of `1/4`. The sign theorem
`boltzmannEntropyFactor_nonneg` ensures conversion to `ℝ≥0∞` loses nothing. Use zero for two
zero products and `+∞` for just one. Zero kernel weight contributes zero even at infinity.
The source does not specify the zero-product conventions in (1.5).

Source: [P. Gérard, *Solutions globales du problème de Cauchy pour l'équation de Boltzmann*
(Exp. 699, pp. 257–258, (0.3)–(0.5); p. 261, Notations; p. 262, (1.5); p. 264, §1.4(b),
(2.1), (2.4)–(2.5) and the following definition)][gerard1988boltzmann]. -/
noncomputable def gerardBoltzmannCollision {d : ℕ} [_hd : NeZero d]
    (q : E d × E d × S d → ℝ≥0) (_hq : Measurable q)
    (_hsymm : ∀ (x V W : E d) (ω η : S d), ‖V‖ = ‖W‖ →
      |inner ℝ V (ω : E d)| = |inner ℝ W (η : E d)| → q (x, V, ω) = q (x, W, η))
    (f : ℝ≥0 → E d → E d → ℝ≥0) (t : ℝ≥0) (x : E d) (_hf : Measurable (f t x)) :
    (E d → ℝ≥0∞) × (E d → ℝ≥0∞) × (E d → ℝ≥0∞) × Option (E d → EReal) × (E d → ℝ≥0∞) :=
  let σ := (volume : Measure (E d)).toSphere
  let μ := (volume : Measure (E d)).prod σ
  let F := f t x
  let k := fun (V : E d) (ω : S d) ↦ (q (x, V, ω) : ℝ≥0∞)
  let a := fun (v : E d) (z : E d × S d) ↦
    let p := inner ℝ (v - z.1) (z.2 : E d) • (z.2 : E d)
    F (v - p) * F (z.1 + p)
  let b := fun (v : E d) (z : E d × S d) ↦ F v * F z.1
  let A := fun V ↦ ∫⁻ ω, k V ω ∂σ
  let gain := fun v : E d ↦ ∫⁻ z, k (v - z.1) z.2 * ↑(a v z) ∂μ
  let loss := fun v : E d ↦ ∫⁻ z, k (v - z.1) z.2 * ↑(b v z) ∂μ
  let collision := if (∀ᵐ v ∂volume, gain v ≠ ⊤) ∨ (∀ᵐ v ∂volume, loss v ≠ ⊤) then
    some (fun v ↦ (gain v : EReal) - (loss v : EReal)) else none
  let D := fun (r s : ℝ≥0) ↦
    (((r : ℝ≥0∞) : EReal) - ((s : ℝ≥0∞) : EReal)) * ENNReal.log ((r : ℝ≥0∞) / s)
  let entropy := fun v : E d ↦ (4 : ℝ≥0∞)⁻¹ * ∫⁻ z, k (v - z.1) z.2 *
    (D (a v z) (b v z)).toENNReal ∂μ
  (A, gain, loss, collision, entropy)

/-- For the measurable kernel and velocity slice of `gerardBoltzmannCollision`, loss at `v`
is the density there times the velocity convolution of the angular integral with that slice.
The identity includes infinite integrals. The position-dependent version is derived here
by holding position fixed; the kernel symmetry is only needed to specify the model.

Source: [P. Gérard, *Solutions globales du problème de Cauchy pour l'équation de Boltzmann*
(Exp. 699, p. 264, (2.1), (2.5))][gerard1988boltzmann]. -/
theorem gerardBoltzmannCollision_loss {d : ℕ} [NeZero d]
    (q : E d × E d × S d → ℝ≥0) (hq : Measurable q)
    (hsymm : ∀ (x V W : E d) (ω η : S d), ‖V‖ = ‖W‖ →
      |inner ℝ V (ω : E d)| = |inner ℝ W (η : E d)| → q (x, V, ω) = q (x, W, η))
    (f : ℝ≥0 → E d → E d → ℝ≥0) (t : ℝ≥0) (x : E d) (hf : Measurable (f t x)) (v : E d) :
    let (A, _, loss, _, _) := gerardBoltzmannCollision q hq hsymm f t x hf
    loss v = ↑(f t x v) * lconvolution A (fun u ↦ ↑(f t x u)) volume v := by
  dsimp only [gerardBoltzmannCollision]
  rw [lconvolution_comm, lconvolution_def, lintegral_prod _ (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_congr fun u ↦ ?_
  dsimp only
  rw [lintegral_mul_const' (↑(f t x v * f t x u)) _ ENNReal.coe_ne_top,
    ENNReal.coe_mul, neg_add_eq_sub]
  ac_rfl

end StatisticalMechanics
