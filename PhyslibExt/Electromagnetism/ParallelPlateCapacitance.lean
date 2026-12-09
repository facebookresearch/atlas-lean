/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Field of charged sheets and the parallel-plate capacitance

The Coulomb fields of expanding disks converge to the field of a charged sheet away from its
plane. For positive permittivity, superposition gives the field between two oppositely charged
sheets with positive separation and its vanishing outside them. The constant field integral
and the charge identity give the capacitance for positive plate area.

The proof evaluates the angular and radial integrals, then takes the radius to infinity.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 5-6, Eqs. (5.3)–(5.6), and Section 6-10, Eqs. (6.33)–(6.34).
-/

open Filter Topology MeasureTheory

namespace MathlibExt.Physics

open Real

private lemma displacement_norm (c s θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c]‖ =
      sqrt (s ^ 2 + (x 2 - c) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_succ, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  nlinarith [sin_sq_add_cos_sq θ]

private lemma angular_integral (c s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (∫ θ in (0 : ℝ)..(2 * π), x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c]) =
      (2 * π * (x 2 - c)) • EuclideanSpace.single 2 1 := by
  have hc : Continuous (fun θ : ℝ =>
      x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c]) := by
    apply continuous_const.sub
    apply (EuclideanSpace.equiv (ι := Fin 3) (𝕜 := ℝ)).symm.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun θ : ℝ => x 0 + s * cos θ)
      fun_prop
    · change Continuous (fun θ : ℝ => x 1 + s * sin θ)
      fun_prop
    · exact continuous_const
  ext i
  have hp := (EuclideanSpace.proj i).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 (2 * π))
  change (∫ θ in (0 : ℝ)..(2 * π), (x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c]) i) =
    (∫ θ in (0 : ℝ)..(2 * π), x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c]) i at hp
  rw [← hp]
  fin_cases i <;>
    simp [PiLp.sub_apply, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, Continuous.intervalIntegrable,
      continuous_const]
  ring

private lemma radial_integral (z R : ℝ) (hz : z ≠ 0) :
    (∫ s in (0 : ℝ)..R, s * (sqrt (s ^ 2 + z ^ 2) ^ 3)⁻¹) =
      |z|⁻¹ - (sqrt (R ^ 2 + z ^ 2))⁻¹ := by
  have hpos (s : ℝ) : 0 < s ^ 2 + z ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_ne_zero hz)
  have hder (s : ℝ) : HasDerivAt (fun s => -(sqrt (s ^ 2 + z ^ 2))⁻¹)
      (s * (sqrt (s ^ 2 + z ^ 2) ^ 3)⁻¹) s := by
    convert (((((hasDerivAt_id' s).pow 2).add_const (z ^ 2)).sqrt
      (ne_of_gt (hpos s))).inv (ne_of_gt (sqrt_pos.2 (hpos s)))).fun_neg using 1
    simp only [Pi.pow_apply]
    field_simp [ne_of_gt (sqrt_pos.2 (hpos s))]
    ring
  have hc : Continuous (fun s : ℝ => s * (sqrt (s ^ 2 + z ^ 2) ^ 3)⁻¹) := by
    exact continuous_id.mul ((((continuous_id.pow 2).add continuous_const).sqrt.pow 3).inv₀
      (fun s => pow_ne_zero _ (ne_of_gt (sqrt_pos.2 (hpos s)))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    (hc.intervalIntegrable (μ := volume) 0 R)]
  simp [sqrt_sq_eq_abs]
  ring

private lemma disk_formula (ε c σ R : ℝ) (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x 2 ≠ c) :
    (1 / (4 * π * ε)) • (∫ s in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(2 * π),
      s • σ • (‖x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c]‖ ^ 3)⁻¹ •
        (x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c])) =
      (σ / (2 * ε) * ((x 2 - c) * |x 2 - c|⁻¹ -
        (x 2 - c) * (sqrt (R ^ 2 + (x 2 - c) ^ 2))⁻¹)) •
        EuclideanSpace.single 2 1 := by
  simp_rw [displacement_norm, intervalIntegral.integral_smul, angular_integral, smul_smul]
  have heq (s : ℝ) : s * (σ * ((sqrt (s ^ 2 + (x 2 - c) ^ 2) ^ 3)⁻¹ *
      (2 * π * (x 2 - c)))) =
      (σ * (2 * π * (x 2 - c))) * (s * (sqrt (s ^ 2 + (x 2 - c) ^ 2) ^ 3)⁻¹) := by
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul,
    radial_integral _ _ (sub_ne_zero.mpr hx), smul_smul]
  congr 1
  field_simp [hε, pi_ne_zero]
  ring

private lemma sheet_limit (ε c σ : ℝ) (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) (hx : x 2 ≠ c) :
    Tendsto (fun R => (1 / (4 * π * ε)) •
      ∫ s in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(2 * π),
        s • σ • (‖x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c]‖ ^ 3)⁻¹ •
          (x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c])) atTop
      (𝓝 ((σ / (2 * ε) * SignType.sign (x 2 - c)) • EuclideanSpace.single 2 1)) := by
  simp_rw [disk_formula ε c σ _ hε x hx]
  have hinv : Tendsto (fun R : ℝ => (sqrt (R ^ 2 + (x 2 - c) ^ 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop ((x 2 - c) ^ 2)
        (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))))
  have hsign : (x 2 - c) * |x 2 - c|⁻¹ = (SignType.sign (x 2 - c) : ℝ) := by
    rw [← div_eq_mul_inv, div_eq_iff (abs_ne_zero.mpr (sub_ne_zero.mpr hx))]
    exact (sign_mul_abs (x 2 - c)).symm
  simpa only [mul_zero, sub_zero, hsign] using
    ((tendsto_const_nhds.sub (hinv.const_mul (x 2 - c))).const_mul
      (σ / (2 * ε))).smul_const (EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) 1)

/-- Let `σ : ℝ` and `ε₀ > 0`, and work in `ℝ³` with coordinates indexed `0, 1, 2` for `x₁, x₂, x₃`
and `e₃` the third unit vector. For a uniform surface charge `σ` on the plane `x₃ = c₀`, let
`disk c₀ σ R x` be the Coulomb field at `x` of its part in the disk of radius `R` centred at
the foot `(x 0, x 1, c₀)` of `x`, that is
`(1 / (4 * π * ε₀)) • ∫ s in 0..R, ∫ θ in 0..2π, s * σ * ‖x - y‖⁻³ • (x - y)`
with `y = (x 0 + s * cos θ, x 1 + s * sin θ, c₀)`. Then:

1. for `x 2 ≠ c₀`, `disk c₀ σ R x` tends as `R → ∞` to `(σ / (2 * ε₀)) * sign (x 2 - c₀) • e₃`;
2. for densities `σ` on `x₃ = 0` and `-σ` on `x₃ = d`, `d > 0`, the superposed fields
   `disk 0 σ R x - disk d σ R x` tend, for `x 2 ∉ {0, d}`, to `(σ / ε₀) • e₃` if `0 < x 2 < d`
   and to `0` if `x 2 < 0` or `x 2 > d`;
3. the potential difference `V = ∫ t in 0..d, (σ / ε₀)` of that field across the gap is
   `σ * d / ε₀`, and for a plate of area `A > 0`, the charge `Q = σ * A` satisfies `Q = C * V` with
   `C = ε₀ * A / d`.

For finite plates this is the idealization that neglects the fringing field at the edges.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 5-6, Eqs. (5.3)–(5.6), and Section 6-10, Eqs. (6.33)–(6.34). -/
public theorem parallelPlate_capacitance {σ ε₀ : ℝ} (hε : 0 < ε₀) :
    let disk : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun c₀ σ R x => (1 / (4 * π * ε₀)) • ∫ s in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(2 * π),
        s • σ • (‖x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c₀]‖ ^ 3)⁻¹ •
          (x - !₂[x 0 + s * cos θ, x 1 + s * sin θ, c₀])
    let e₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    (∀ (c₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), x 2 ≠ c₀ →
      Tendsto (fun R => disk c₀ σ R x) atTop
        (𝓝 ((σ / (2 * ε₀) * SignType.sign (x 2 - c₀)) • e₃))) ∧
    (∀ (d : ℝ) (x : EuclideanSpace ℝ (Fin 3)), 0 < d → x 2 ≠ 0 → x 2 ≠ d →
      Tendsto (fun R => disk 0 σ R x - disk d σ R x) atTop
        (𝓝 ((if 0 < x 2 ∧ x 2 < d then σ / ε₀ else 0) • e₃))) ∧
    ∀ (d A : ℝ), 0 < d → 0 < A →
      (∫ _t in (0 : ℝ)..d, σ / ε₀) = σ * d / ε₀ ∧ σ * A = ε₀ * A / d * (σ * d / ε₀)
    := by
  dsimp only
  refine ⟨fun c x hx => sheet_limit ε₀ c σ (ne_of_gt hε) x hx, ?_, ?_⟩
  · intro d x hd hx0 hxd
    have h := (sheet_limit ε₀ 0 σ (ne_of_gt hε) x hx0).sub
      (sheet_limit ε₀ d σ (ne_of_gt hε) x hxd)
    have heq :
        (σ / (2 * ε₀) * SignType.sign (x 2 - 0)) • EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) 1 -
          (σ / (2 * ε₀) * SignType.sign (x 2 - d)) • EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) 1 =
        (if 0 < x 2 ∧ x 2 < d then σ / ε₀ else 0) •
          EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) 1 := by
      rw [← sub_smul]
      congr 1
      simp only [sub_zero]
      by_cases h0 : 0 < x 2
      · by_cases hgap : x 2 < d
        · simp [h0, hgap, sign_pos h0, sign_neg (sub_neg.mpr hgap)]
          ring
        · have habove : d < x 2 := lt_of_le_of_ne (le_of_not_gt hgap) hxd.symm
          simp [h0, hgap, sign_pos h0, sign_pos (sub_pos.mpr habove)]
      · have hbelow : x 2 < 0 := lt_of_le_of_ne (le_of_not_gt h0) hx0
        simp [h0, sign_neg hbelow, sign_neg (sub_neg.mpr (hbelow.trans hd))]
    simpa only [heq] using h
  · intro d A hd _hA
    constructor
    · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    · field_simp [ne_of_gt hε, ne_of_gt hd]

end MathlibExt.Physics
