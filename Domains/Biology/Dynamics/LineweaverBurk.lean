/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten

/-!
# Lineweaver–Burk double-reciprocal form of the Michaelis–Menten rate law

For positive `V` and `KM`, the Michaelis–Menten rate is positive at every positive
substrate concentration (`mmRate_pos`) and satisfies the double-reciprocal identity
`1 / v(s) = 1 / V + (KM / V) * (1 / s)` (`doubleRecip_eq`). The reciprocal-rate points
are exactly the positive-abscissa points of that affine line (`mem_line_iff`), which
has slope `KM / V` (`line_sub`), vertical intercept `1 / V` (`line_zero`) and horizontal
intercept `-1 / KM` (`line_eq_zero_iff`); each pair of slope and intercepts recovers
both parameters (`recover_of_slope_intercept`, `recover_of_slope_horiz`,
`recover_of_intercepts`). The theorem `lineweaverBurk` combines all of these facts.

Sources: J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten
kinetic constants from various linear transformations", Journal of Biological Chemistry
240(2) (1965), 863–869, Equations 1 and 1c; NC-IUB Panel on Enzyme Kinetics,
"Symbolism and terminology in enzyme kinetics, Recommendations 1981", European Journal
of Biochemistry 128 (1982), 281–291, Section 4.2, Equation (10).
-/

@[expose] public section

namespace Domains.Biology.LineweaverBurk

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- For positive `V` and `KM`, the Michaelis–Menten rate is positive at every positive
substrate concentration. -/
private theorem mmRate_pos {V KM s : ℝ} (hV : 0 < V) (hKM : 0 < KM) (hs : 0 < s) :
    0 < mmRate V KM s := by
  simpa [mmRate] using
    mmRate_strictMono hV hKM (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs

/-- The Lineweaver–Burk double-reciprocal identity: for positive `V`, `KM` and `s`,
`1 / mmRate V KM s = 1 / V + (KM / V) * (1 / s)`. -/
private theorem doubleRecip_eq {V KM s : ℝ} (hV : 0 < V) (hKM : 0 < KM) (hs : 0 < s) :
    1 / mmRate V KM s = 1 / V + KM / V * (1 / s) := by
  have hV' : V ≠ 0 := ne_of_gt hV
  have hs' : s ≠ 0 := ne_of_gt hs
  have hVs : V * s ≠ 0 := mul_ne_zero hV' hs'
  have hKMs : KM + s ≠ 0 := ne_of_gt (add_pos hKM hs)
  unfold mmRate
  field_simp
  ring

/-- The reciprocal-rate points are exactly the positive-abscissa points of the affine
line `y = 1 / V + (KM / V) * x`. -/
private theorem mem_line_iff {V KM x y : ℝ} (hV : 0 < V) (hKM : 0 < KM) :
    (∃ s : ℝ, 0 < s ∧ x = 1 / s ∧ y = 1 / mmRate V KM s) ↔
      0 < x ∧ y = 1 / V + KM / V * x := by
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    exact ⟨one_div_pos.mpr hs, doubleRecip_eq hV hKM hs⟩
  · rintro ⟨hx, hy⟩
    refine ⟨1 / x, one_div_pos.mpr hx, (one_div_one_div x).symm, ?_⟩
    rw [hy, doubleRecip_eq hV hKM (one_div_pos.mpr hx), one_div_one_div]

/-- An affine line has constant slope: differences of values scale by `m`. -/
private theorem line_sub {m b x₁ x₂ : ℝ} :
    (b + m * x₂) - (b + m * x₁) = m * (x₂ - x₁) := by
  ring

/-- An affine line meets the vertical axis at its intercept `b`. -/
private theorem line_zero {m b : ℝ} : b + m * (0 : ℝ) = b := by
  ring

/-- For positive `V` and `KM`, the affine line `1 / V + (KM / V) * x` vanishes exactly at
the horizontal intercept `-1 / KM`. -/
private theorem line_eq_zero_iff {V KM x : ℝ} (hV : 0 < V) (hKM : 0 < KM) :
    1 / V + KM / V * x = 0 ↔ x = -1 / KM := by
  have hV' : V ≠ 0 := ne_of_gt hV
  have hKM' : KM ≠ 0 := ne_of_gt hKM
  have hm : KM / V ≠ 0 := div_ne_zero hKM' hV'
  constructor
  · intro h
    have hmx : KM / V * x = -(1 / V) := by linear_combination h
    have hx : x = -(1 / V) / (KM / V) := by
      rw [eq_div_iff hm]
      linear_combination hmx
    rw [hx]
    field_simp
  · intro h
    rw [h]
    field_simp
    ring

/-- For positive `V`, the slope `KM / V` and the vertical intercept `1 / V` recover
both parameters. -/
private theorem recover_of_slope_intercept {V KM : ℝ} (hV : 0 < V) :
    V = 1 / (1 / V) ∧ KM = KM / V / (1 / V) := by
  have hV' : V ≠ 0 := ne_of_gt hV
  have h1V : (1 : ℝ) / V ≠ 0 := one_div_ne_zero hV'
  refine ⟨(one_div_one_div V).symm, ?_⟩
  rw [eq_div_iff h1V, mul_one_div]

/-- For positive `V` and `KM`, the slope `KM / V` and the horizontal intercept `-1 / KM`
recover both parameters. -/
private theorem recover_of_slope_horiz {V KM : ℝ} (hV : 0 < V) (hKM : 0 < KM) :
    V = -1 / (KM / V * (-1 / KM)) ∧ KM = -1 / (-1 / KM) := by
  have hV' : V ≠ 0 := ne_of_gt hV
  have hKM' : KM ≠ 0 := ne_of_gt hKM
  have hma : KM / V * (-1 / KM) ≠ 0 :=
    mul_ne_zero (div_ne_zero hKM' hV') (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hKM')
  have hneg : (-1 : ℝ) / KM ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr one_ne_zero) hKM'
  constructor
  · field_simp
  · field_simp

/-- For positive `KM`, the vertical intercept `1 / V` and horizontal intercept `-1 / KM`
recover both parameters. -/
private theorem recover_of_intercepts {V KM : ℝ} (hKM : 0 < KM) :
    V = 1 / (1 / V) ∧ KM = -1 / (-1 / KM) := by
  have hKM' : KM ≠ 0 := ne_of_gt hKM
  have hneg : (-1 : ℝ) / KM ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr one_ne_zero) hKM'
  refine ⟨(one_div_one_div V).symm, ?_⟩
  field_simp

/-- For positive `V` and `KM`, the Michaelis–Menten rate is positive at every positive
substrate concentration and satisfies the Lineweaver–Burk double-reciprocal identity.
Its reciprocal-rate points are exactly the positive-abscissa points of the affine line.
The line has slope `m = KM / V`, vertical intercept `b = 1 / V`, and horizontal intercept
`a = -1 / KM`; each pair of these quantities recovers both parameters. The horizontal
intercept is on the extrapolated line, outside the positive-substrate graph.

Sources: J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten
kinetic constants from various linear transformations", Journal of Biological Chemistry
240(2) (1965), 863–869, Equations 1 and 1c; NC-IUB Panel on Enzyme Kinetics,
"Symbolism and terminology in enzyme kinetics, Recommendations 1981", European Journal
of Biochemistry 128 (1982), 281–291, Section 4.2, Equation (10). -/
public theorem lineweaverBurk (V KM : ℝ) (hV : 0 < V) (hKM : 0 < KM) :
    let m := KM / V
    let b := 1 / V
    let a := -1 / KM
    let line : ℝ → ℝ := fun x => b + m * x
    (∀ s : ℝ, 0 < s →
      0 < mmRate V KM s ∧ 1 / mmRate V KM s = b + m * (1 / s)) ∧
    (∀ x y : ℝ,
      (∃ s : ℝ, 0 < s ∧ x = 1 / s ∧ y = 1 / mmRate V KM s) ↔
        0 < x ∧ y = line x) ∧
    (∀ x₁ x₂ : ℝ, line x₂ - line x₁ = m * (x₂ - x₁)) ∧
    line 0 = b ∧
    (∀ x : ℝ, line x = 0 ↔ x = a) ∧
    (V = 1 / b ∧ KM = m / b) ∧
    (V = -1 / (m * a) ∧ KM = -1 / a) ∧
    (V = 1 / b ∧ KM = -1 / a) := by
  refine ⟨fun s hs => ⟨mmRate_pos hV hKM hs, doubleRecip_eq hV hKM hs⟩,
    fun x y => mem_line_iff hV hKM, fun x₁ x₂ => line_sub, line_zero,
    fun x => line_eq_zero_iff hV hKM, recover_of_slope_intercept hV,
    recover_of_slope_horiz hV hKM, recover_of_intercepts hKM⟩

end Domains.Biology.LineweaverBurk
