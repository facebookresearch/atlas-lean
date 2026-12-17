/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Analysis.SpecialFunctions.GouyChapmanBridge
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Gouy–Chapman profile and its boundary-value problems

In the reduced potential `Φ` and the reduced distance `X`, the planar Poisson–Boltzmann equation
for a `1:1` electrolyte is `Φ_XX = sinh Φ`. For `g ∈ (-1, 1)` the Gouy–Chapman profile
`Φ(X) = 2 ln((1 + g e^{-X}) / (1 - g e^{-X}))` solves it on `[0, ∞)` and decays, with slope
`Φ'(X) = -4 g e^{-X} / (1 - g² e^{-2X}) = -2 sinh(Φ(X) / 2)`. The surface charge `h = -Φ'(0)`
determines `g = h / (2 + √(4 + h²))`, and the decaying solution with that charge is unique on
`[0, ∞)`. Likewise the surface potential `Φ₀ = Φ(0)` determines `g = tanh(Φ₀ / 4)`, and the
decaying solution with that surface potential is unique on `[0, ∞)`.

The uniqueness argument uses only monotone quantities. For a decaying solution `Φ` with
derivative `Φ'`, the combinations `ψ = Φ' + 2 sinh(Φ/2)` and `χ = Φ' - 2 sinh(Φ/2)` satisfy
`ψ' = cosh(Φ/2) ψ` and `χ' = -cosh(Φ/2) χ`. Since `cosh ≥ 1`, `χ² e^{2X}` is nonincreasing, so
`χ → 0`; then `ψ → 0`, and since `ψ² e^{-2X}` is nondecreasing, `ψ = 0`. Thus every decaying
solution satisfies `Φ' = -2 sinh(Φ/2)`, the boundary slope fixes `Φ(0)`, and the square of the
difference of two such solutions with the same surface potential is nonincreasing because `sinh`
is increasing.

## References

* Andrei Tokmakoff, *Concepts in Biophysical Chemistry*, Chemistry LibreTexts (2021), §6.7,
  “Ion Distributions Near a Charged Interface,” subsection “Gouy–Chapman Model” (the profile and
  the relation between `g` and the surface charge); G. Gouy, J. Phys. Théor. Appl. 9 (1910)
  457–468; D. L. Chapman, Phil. Mag. 25 (1913) 475–481. The prescribed-charge uniqueness proof
  is written here.
-/

namespace WantedExt.Biology.Biophysics.GouyChapmanWanted

open Filter Topology Set

@[expose] public section

/-- The **Gouy–Chapman profile** `Φ(X) = 2 ln((1 + g e^{-X}) / (1 - g e^{-X}))`. -/
noncomputable def gcProfile (g X : ℝ) : ℝ :=
  2 * Real.log ((1 + g * Real.exp (-X)) / (1 - g * Real.exp (-X)))

/-- `Φ` solves the reduced planar Poisson–Boltzmann equation `Φ_XX = sinh Φ` on `[0, ∞)` with
derivative `Φ'` (both derivatives taken within `[0, ∞)`) and decays: `Φ(X) → 0` as `X → ∞`. -/
def IsDecayingPBSolution (Φ Φ' : ℝ → ℝ) : Prop :=
  (∀ X, 0 ≤ X → HasDerivWithinAt Φ (Φ' X) (Ici 0) X ∧
      HasDerivWithinAt Φ' (Real.sinh (Φ X)) (Ici 0) X) ∧
    Tendsto Φ atTop (𝓝 0)

/-- The slope `-4 g e^{-X} / (1 - g² e^{-2X})` of the Gouy–Chapman profile. -/
private noncomputable def gcSlope (g X : ℝ) : ℝ :=
  -(4 * (g * Real.exp (-X)) / (1 - (g * Real.exp (-X)) ^ 2))

private theorem abs_mul_exp_neg_lt {g : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) {X : ℝ} (hX : 0 ≤ X) :
    |g * Real.exp (-X)| < 1 := by
  have he : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hg' : |g| < 1 := abs_lt.mpr hg
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |g| * Real.exp (-X) ≤ |g| * 1 := by gcongr
    _ < 1 := by linarith

private theorem hasDerivAt_mul_exp_neg (g X : ℝ) :
    HasDerivAt (fun X => g * Real.exp (-X)) (-(g * Real.exp (-X))) X := by
  have h := ((hasDerivAt_neg X).exp).const_mul g
  convert h using 1
  ring

private theorem sinh_log {r : ℝ} (hr : 0 < r) : Real.sinh (Real.log r) = (r - r⁻¹) / 2 := by
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hr]

private theorem hasDerivAt_gcProfile {g X : ℝ} (hu : |g * Real.exp (-X)| < 1) :
    HasDerivAt (gcProfile g) (gcSlope g X) X := by
  have hd := hasDerivAt_mul_exp_neg g X
  set u := g * Real.exp (-X) with hu_def
  have hu1 : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hu2 : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have hq := (hd.const_add 1).div (hd.const_sub 1) hu1.ne'
  have h2 := (hq.log (div_pos hu2 hu1).ne').const_mul 2
  change HasDerivAt (fun X => 2 * Real.log ((1 + g * Real.exp (-X)) / (1 - g * Real.exp (-X))))
    (gcSlope g X) X
  convert h2 using 1
  simp only [Pi.div_apply]
  rw [gcSlope, ← hu_def]
  have h3 : (1 : ℝ) - u ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

private theorem hasDerivAt_gcSlope {g X : ℝ} (hu : |g * Real.exp (-X)| < 1) :
    HasDerivAt (gcSlope g) (Real.sinh (gcProfile g X)) X := by
  have hd := hasDerivAt_mul_exp_neg g X
  set u := g * Real.exp (-X) with hu_def
  have hu1 : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hu2 : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have hden : (1 : ℝ) - u ^ 2 ≠ 0 := by nlinarith
  have hq := ((hd.const_mul 4).div ((hd.pow 2).const_sub 1) hden).neg
  change HasDerivAt (fun X => -(4 * (g * Real.exp (-X)) / (1 - (g * Real.exp (-X)) ^ 2)))
    (Real.sinh (gcProfile g X)) X
  have hr : 0 < (1 + u) / (1 - u) := div_pos hu2 hu1
  have key : Real.sinh (gcProfile g X) = 4 * u * (1 + u ^ 2) / (1 - u ^ 2) ^ 2 := by
    rw [gcProfile, ← hu_def, show 2 * Real.log ((1 + u) / (1 - u)) =
        Real.log (((1 + u) / (1 - u)) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.sinh_eq, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
    ring
  rw [key]
  convert hq using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [← hu_def]
  field_simp
  ring

private theorem gcSlope_eq {g X : ℝ} (hu : |g * Real.exp (-X)| < 1) :
    gcSlope g X = -(2 * Real.sinh (gcProfile g X / 2)) := by
  set u := g * Real.exp (-X) with hu_def
  have hu1 : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hu2 : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have hden : (1 : ℝ) - u ^ 2 ≠ 0 := by nlinarith
  rw [gcSlope, gcProfile, ← hu_def, mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
    sinh_log (div_pos hu2 hu1)]
  field_simp
  ring

private theorem tendsto_gcProfile (g : ℝ) : Tendsto (gcProfile g) atTop (𝓝 0) := by
  have hu : Tendsto (fun X => g * Real.exp (-X)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul g
  have hq : Tendsto (fun X => (1 + g * Real.exp (-X)) / (1 - g * Real.exp (-X))) atTop
      (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add hu |>.div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hu) (by norm_num)
    rw [show ((1 : ℝ) + 0) / (1 - 0) = 1 by norm_num] at this
    exact this
  have := (hq.log one_ne_zero).const_mul 2
  rw [Real.log_one, mul_zero] at this
  exact this

private theorem antitoneOn_Ici_of_hasDerivWithinAt {f f' : ℝ → ℝ}
    (hf : ∀ X, 0 ≤ X → HasDerivWithinAt f (f' X) (Ici 0) X) (h0 : ∀ X, 0 < X → f' X ≤ 0) :
    AntitoneOn f (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici 0) ?_ ?_ ?_
  · exact fun X hX => (hf X hX).continuousWithinAt
  · intro X hX
    rw [interior_Ici] at hX ⊢
    exact (hf X (le_of_lt hX)).mono Ioi_subset_Ici_self
  · intro X hX
    rw [interior_Ici] at hX
    exact h0 X hX

private theorem monotoneOn_Ici_of_hasDerivWithinAt {f f' : ℝ → ℝ}
    (hf : ∀ X, 0 ≤ X → HasDerivWithinAt f (f' X) (Ici 0) X) (h0 : ∀ X, 0 < X → 0 ≤ f' X) :
    MonotoneOn f (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici 0) ?_ ?_ ?_
  · exact fun X hX => (hf X hX).continuousWithinAt
  · intro X hX
    rw [interior_Ici] at hX ⊢
    exact (hf X (le_of_lt hX)).mono Ioi_subset_Ici_self
  · intro X hX
    rw [interior_Ici] at hX
    exact h0 X hX

/-- A decaying solution of `Φ_XX = sinh Φ` on `[0, ∞)` satisfies `Φ' = -2 sinh(Φ / 2)` there. -/
private theorem slope_eq_of_isDecayingPBSolution {Φ Φ' : ℝ → ℝ} (hsol : IsDecayingPBSolution Φ Φ')
    {X : ℝ} (hX : 0 ≤ X) : Φ' X = -(2 * Real.sinh (Φ X / 2)) := by
  obtain ⟨hder, hlim⟩ := hsol
  -- derivative of `sinh (Φ / 2)`
  have hs : ∀ Y, 0 ≤ Y → HasDerivWithinAt (fun Y => Real.sinh (Φ Y / 2))
      (Real.cosh (Φ Y / 2) * (Φ' Y / 2)) (Ici 0) Y := fun Y hY =>
    (Real.hasDerivAt_sinh _).comp_hasDerivWithinAt Y ((hder Y hY).1.div_const 2)
  have hsinh : ∀ Y, Real.sinh (Φ Y) = 2 * Real.sinh (Φ Y / 2) * Real.cosh (Φ Y / 2) := by
    intro Y
    rw [← Real.sinh_two_mul]
    ring_nf
  -- `χ = Φ' - 2 sinh(Φ/2)` decays
  set χ : ℝ → ℝ := fun Y => Φ' Y - 2 * Real.sinh (Φ Y / 2) with hχ
  have hχd : ∀ Y, 0 ≤ Y → HasDerivWithinAt (fun Y => χ Y ^ 2 * Real.exp (2 * Y))
      (2 * χ Y ^ 2 * Real.exp (2 * Y) * (1 - Real.cosh (Φ Y / 2))) (Ici 0) Y := by
    intro Y hY
    have h1 := ((hder Y hY).2.sub ((hs Y hY).const_mul 2)).pow 2
    have h2 := ((hasDerivAt_id Y).const_mul 2).exp.hasDerivWithinAt (s := Ici 0)
    refine (h1.mul h2).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.sub_apply, hχ, hsinh, id, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hχanti := antitoneOn_Ici_of_hasDerivWithinAt hχd fun Y _ => by
    have h1 : 0 ≤ 2 * χ Y ^ 2 * Real.exp (2 * Y) := by positivity
    have h2 : 1 - Real.cosh (Φ Y / 2) ≤ 0 := by linarith [Real.one_le_cosh (Φ Y / 2)]
    exact mul_nonpos_of_nonneg_of_nonpos h1 h2
  have hχbound : ∀ Y, 0 ≤ Y → |χ Y| ≤ |χ 0| * Real.exp (-Y) := by
    intro Y hY
    have h := hχanti ((Set.mem_Ici.mpr le_rfl)) hY hY
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
    have he : 0 < Real.exp (2 * Y) := Real.exp_pos _
    calc χ Y ^ 2 = χ Y ^ 2 * Real.exp (2 * Y) * Real.exp (↑(2 : ℕ) * -Y) := by
          rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf; simp
      _ ≤ χ 0 ^ 2 * Real.exp (↑(2 : ℕ) * -Y) := by gcongr
  have hχlim : Tendsto χ atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul |χ 0|))
    filter_upwards [eventually_ge_atTop 0] with Y hY
    simpa [Real.norm_eq_abs] using hχbound Y hY
  -- `ψ = Φ' + 2 sinh(Φ/2)` tends to zero, and `ψ² e^{-2X}` is nondecreasing
  set ψ : ℝ → ℝ := fun Y => Φ' Y + 2 * Real.sinh (Φ Y / 2) with hψ
  have hψlim : Tendsto ψ atTop (𝓝 0) := by
    have hsl : Tendsto (fun Y => Real.sinh (Φ Y / 2)) atTop (𝓝 0) := by
      have h := hlim.div_const 2
      rw [zero_div] at h
      have h2 := (Real.continuous_sinh.tendsto 0).comp h
      rw [Real.sinh_zero] at h2
      exact h2
    have := hχlim.add (hsl.const_mul 4)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun Y => ?_
    simp only [hχ, hψ]
    ring
  have hψd : ∀ Y, 0 ≤ Y → HasDerivWithinAt (fun Y => ψ Y ^ 2 * Real.exp (-(2 * Y)))
      (2 * ψ Y ^ 2 * Real.exp (-(2 * Y)) * (Real.cosh (Φ Y / 2) - 1)) (Ici 0) Y := by
    intro Y hY
    have h1 := ((hder Y hY).2.add ((hs Y hY).const_mul 2)).pow 2
    have h2 := ((hasDerivAt_id Y).const_mul 2).neg.exp.hasDerivWithinAt (s := Ici 0)
    refine (h1.mul h2).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.add_apply, Pi.neg_apply, hψ, hsinh, id, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    ring
  have hψmono := monotoneOn_Ici_of_hasDerivWithinAt hψd fun Y _ => by
    have h1 : 0 ≤ 2 * ψ Y ^ 2 * Real.exp (-(2 * Y)) := by positivity
    have h2 : 0 ≤ Real.cosh (Φ Y / 2) - 1 := by linarith [Real.one_le_cosh (Φ Y / 2)]
    exact mul_nonneg h1 h2
  have hF : Tendsto (fun Y => ψ Y ^ 2 * Real.exp (-(2 * Y))) atTop (𝓝 0) := by
    have he : Tendsto (fun Y : ℝ => Real.exp (-(2 * Y))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℝ) < 2))
    simpa using (hψlim.pow 2).mul he
  have hle : ψ X ^ 2 * Real.exp (-(2 * X)) ≤ 0 := by
    refine ge_of_tendsto hF ?_
    filter_upwards [eventually_ge_atTop X] with Y hY
    exact hψmono hX (hX.trans hY) hY
  have hψX : ψ X = 0 := by
    have he : 0 < Real.exp (-(2 * X)) := Real.exp_pos _
    have : ψ X ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  simp only [hψ] at hψX
  linarith

/-- For `g ∈ (-1, 1)`, the profile `gcProfile g` with its slope is a decaying solution. -/
private theorem isDecayingPBSolution_gcProfile {g : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) :
    IsDecayingPBSolution (gcProfile g) (gcSlope g) :=
  ⟨fun _ hX => ⟨(hasDerivAt_gcProfile (abs_mul_exp_neg_lt hg hX)).hasDerivWithinAt,
    (hasDerivAt_gcSlope (abs_mul_exp_neg_lt hg hX)).hasDerivWithinAt⟩, tendsto_gcProfile g⟩

/-- For `g ∈ (-1, 1)`, a decaying solution that agrees with `gcProfile g` at `0` agrees with it
on `[0, ∞)`: both satisfy `Φ' = -2 sinh(Φ/2)`, and the square of their difference is
nonincreasing because `sinh` is increasing. -/
private theorem eq_gcProfile_of_eq_zero {g : ℝ} (hg : g ∈ Ioo (-1 : ℝ) 1) {Φ Φ' : ℝ → ℝ}
    (hΦ : IsDecayingPBSolution Φ Φ') (hzero : Φ 0 = gcProfile g 0) {X : ℝ} (hX : 0 ≤ X) :
    Φ X = gcProfile g X := by
  have hsol := isDecayingPBSolution_gcProfile hg
  have hΦslope : ∀ Y, 0 ≤ Y → Φ' Y = -(2 * Real.sinh (Φ Y / 2)) := fun Y hY =>
    slope_eq_of_isDecayingPBSolution hΦ hY
  have hGslope : ∀ Y, 0 ≤ Y → gcSlope g Y = -(2 * Real.sinh (gcProfile g Y / 2)) :=
    fun Y hY => gcSlope_eq (abs_mul_exp_neg_lt hg hY)
  have hmono : ∀ a b : ℝ, 0 ≤ (a - b) * (Real.sinh (a / 2) - Real.sinh (b / 2)) := by
    intro a b
    rcases le_total a b with hab | hab
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (by linarith [Real.sinh_le_sinh.mpr (show a / 2 ≤ b / 2 by linarith)])
    · exact mul_nonneg (by linarith)
        (by linarith [Real.sinh_le_sinh.mpr (show b / 2 ≤ a / 2 by linarith)])
  have hDd : ∀ Y, 0 ≤ Y → HasDerivWithinAt (fun Y => (Φ Y - gcProfile g Y) ^ 2)
      (-(4 * ((Φ Y - gcProfile g Y) *
        (Real.sinh (Φ Y / 2) - Real.sinh (gcProfile g Y / 2))))) (Ici 0) Y := by
    intro Y hY
    have h1 := ((hΦ.1 Y hY).1.sub (hsol.1 Y hY).1).pow 2
    refine h1.congr_deriv ?_
    simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [hΦslope Y hY, hGslope Y hY]
    ring
  have hanti := antitoneOn_Ici_of_hasDerivWithinAt hDd fun Y _ => by
    linarith [hmono (Φ Y) (gcProfile g Y)]
  have h := hanti (Set.mem_Ici.mpr le_rfl) hX hX
  simp only [hzero, sub_self] at h
  have : (Φ X - gcProfile g X) ^ 2 = 0 := le_antisymm (by simpa using h) (sq_nonneg _)
  linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this]

/-- **Prescribed surface charge** (labelled extension of Tokmakoff, Section 6.7): for every real
`h`, with `g = h / (2 + √(4 + h²))`, the profile `gcProfile g` has a derivative `Φ'` making it a
decaying solution of `Φ_XX = sinh Φ` on `[0, ∞)` with `-Φ'(0) = h`, and every decaying solution
`Φ` with derivative `Φ'` and `-Φ'(0) = h` equals `gcProfile g` on `[0, ∞)`.

Source: Tokmakoff, Section 6.7, after Gouy (1910) and Chapman (1913). -/
public theorem existsUnique_charge (h : ℝ) :
    (∃ Φ' : ℝ → ℝ, IsDecayingPBSolution (gcProfile (h / (2 + Real.sqrt (4 + h ^ 2)))) Φ' ∧
        -Φ' 0 = h) ∧
      ∀ Φ Φ' : ℝ → ℝ, IsDecayingPBSolution Φ Φ' → -Φ' 0 = h →
        ∀ X, 0 ≤ X → Φ X = gcProfile (h / (2 + Real.sqrt (4 + h ^ 2))) X := by
  set g := h / (2 + Real.sqrt (4 + h ^ 2)) with hg_def
  obtain ⟨hg, hgh⟩ :=
    MathlibExt.Biology.Biophysics.GouyChapmanWanted.potential_g_charge_bridge.2.2.1 h
  rw [← hg_def] at hg hgh
  have hsol := isDecayingPBSolution_gcProfile hg
  have hslope0 : -gcSlope g 0 = h := by
    rw [← hgh, gcSlope]
    simp
  refine ⟨⟨gcSlope g, hsol, hslope0⟩, ?_⟩
  intro Φ Φ' hΦ hΦ0 X hX
  have hzero : Φ 0 = gcProfile g 0 := by
    have h1 := slope_eq_of_isDecayingPBSolution hΦ le_rfl
    have h2 := gcSlope_eq (abs_mul_exp_neg_lt hg le_rfl)
    have : Real.sinh (Φ 0 / 2) = Real.sinh (gcProfile g 0 / 2) := by linarith
    linarith [Real.sinh_injective this]
  exact eq_gcProfile_of_eq_zero hg hΦ hzero hX

/-- **Prescribed surface potential** (Gouy 1910, Chapman 1913; Tokmakoff, Section 6.7): for every
real `Φ₀`, with `g = tanh(Φ₀ / 4)`, the profile `gcProfile g` (with its derivative) is a decaying
solution of `Φ_XX = sinh Φ` on `[0, ∞)` with `Φ(0) = Φ₀`, and every decaying solution `Φ` with
`Φ(0) = Φ₀` (and any derivative `Φ'`) equals `gcProfile g` on `[0, ∞)`.

Source: Tokmakoff, Section 6.7, after Gouy (1910) and Chapman (1913). -/
public theorem existsUnique_potential (Φ₀ : ℝ) :
    (∃ Φ' : ℝ → ℝ, IsDecayingPBSolution (gcProfile (Real.tanh (Φ₀ / 4))) Φ') ∧
      gcProfile (Real.tanh (Φ₀ / 4)) 0 = Φ₀ ∧
      ∀ Φ Φ' : ℝ → ℝ, IsDecayingPBSolution Φ Φ' → Φ 0 = Φ₀ →
        ∀ X, 0 ≤ X → Φ X = gcProfile (Real.tanh (Φ₀ / 4)) X := by
  obtain ⟨hg, hlog⟩ :=
    MathlibExt.Biology.Biophysics.GouyChapmanWanted.potential_g_charge_bridge.1 Φ₀
  have hzero : gcProfile (Real.tanh (Φ₀ / 4)) 0 = Φ₀ := by
    simpa [gcProfile] using hlog
  refine ⟨⟨_, isDecayingPBSolution_gcProfile hg⟩, hzero, ?_⟩
  intro Φ Φ' hΦ hΦ0 X hX
  exact eq_gcProfile_of_eq_zero hg hΦ (hΦ0.trans hzero.symm) hX

end

end WantedExt.Biology.Biophysics.GouyChapmanWanted
