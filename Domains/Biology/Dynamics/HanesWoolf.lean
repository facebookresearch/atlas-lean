/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten

/-!
# Hanes–Woolf form of the Michaelis–Menten rate law

For positive `V` and `KM`, the Michaelis–Menten rate is positive at every positive
substrate concentration (`mmRate_pos`) and satisfies the Hanes–Woolf identity
`s / v(s) = KM / V + (1 / V) * s` (`hanesWoolf_eq`). The substrate-over-rate points
are exactly the positive-abscissa points of that affine line (`mem_line_iff`), which
has slope `1 / V` and vertical intercept `KM / V` (both by `ring`) and horizontal
intercept `-KM` (`line_eq_zero_iff`). Its slope and intercept are, respectively, the
intercept and slope of the Lineweaver–Burk double-reciprocal line (proved inline
by `field_simp` and `ring`).
The theorem `hanesWoolf` combines all of these facts.

Sources: J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten
kinetic constants from various linear transformations", Journal of Biological Chemistry
240(2) (1965), 863–869, Equation 1b; NC-IUB Panel on Enzyme Kinetics,
"Symbolism and terminology in enzyme kinetics, Recommendations 1981", European Journal
of Biochemistry 128 (1982), 281–291, Section 6.4; C. S. Hanes, "Studies on plant
amylases: the effect of starch concentration upon the velocity of hydrolysis by the
amylase of germinated barley", Biochemical Journal 26(5) (1932), 1406–1421
(history only).
-/

@[expose] public section

namespace Domains.Biology.Dynamics.HanesWoolf

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- For positive `V` and `KM`, the Michaelis–Menten rate is positive at every positive
substrate concentration. -/
private theorem mmRate_pos {V KM s : ℝ} (hV : 0 < V) (hKM : 0 < KM) (hs : 0 < s) :
    0 < mmRate V KM s := by
  unfold mmRate
  exact div_pos (mul_pos hV hs) (add_pos hKM hs)

/-- The Hanes–Woolf identity: for positive `V`, `KM` and `s`,
`s / mmRate V KM s = KM / V + 1 / V * s`. -/
private theorem hanesWoolf_eq {V KM s : ℝ} (hV : 0 < V) (hKM : 0 < KM) (hs : 0 < s) :
    s / mmRate V KM s = KM / V + 1 / V * s := by
  have hV' : V ≠ 0 := ne_of_gt hV
  have hs' : s ≠ 0 := ne_of_gt hs
  have hKMs : KM + s ≠ 0 := ne_of_gt (add_pos hKM hs)
  unfold mmRate
  field_simp

/-- For positive `V` and `KM`, the substrate-over-rate points are exactly the
positive-abscissa points of the affine line `y = KM / V + (1 / V) * x`. -/
private theorem mem_line_iff {V KM x y : ℝ} (hV : 0 < V) (hKM : 0 < KM) :
    (∃ s : ℝ, 0 < s ∧ x = s ∧ y = s / mmRate V KM s) ↔
      0 < x ∧ y = KM / V + 1 / V * x := by
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    exact ⟨hs, hanesWoolf_eq hV hKM hs⟩
  · rintro ⟨hx, hy⟩
    refine ⟨x, hx, rfl, ?_⟩
    rw [hy]
    exact (hanesWoolf_eq hV hKM hx).symm

/-- For positive `V`, the affine line `KM / V + (1 / V) * x` vanishes exactly at
the horizontal intercept `-KM`. -/
private theorem line_eq_zero_iff {V KM x : ℝ} (hV : 0 < V) :
    KM / V + 1 / V * x = 0 ↔ x = -KM := by
  have hV' : V ≠ 0 := ne_of_gt hV
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- For positive `V` and `KM`, the Michaelis–Menten rate is positive at every positive
substrate concentration and satisfies the Hanes–Woolf identity
`s / v(s) = KM / V + s / V`. Its substrate-over-rate points are exactly the
positive-abscissa points of the affine line. The line has slope `m = 1 / V`,
vertical intercept `b = KM / V`, and horizontal intercept `a = -KM`. The slope
and intercept are, respectively, the intercept and slope of the Lineweaver–Burk
double-reciprocal line. The horizontal intercept is on the extrapolated line,
outside the positive-substrate graph.

Sources: J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten
kinetic constants from various linear transformations", Journal of Biological Chemistry
240(2) (1965), 863–869, Equation 1b; NC-IUB Panel on Enzyme Kinetics,
"Symbolism and terminology in enzyme kinetics, Recommendations 1981", European Journal
of Biochemistry 128 (1982), 281–291, Section 6.4; C. S. Hanes, "Studies on plant
amylases: the effect of starch concentration upon the velocity of hydrolysis by the
amylase of germinated barley", Biochemical Journal 26(5) (1932), 1406–1421
(history only). -/
public theorem hanesWoolf (V KM : ℝ) (hV : 0 < V) (hKM : 0 < KM) :
    let m := 1 / V
    let b := KM / V
    let a := -KM
    let line : ℝ → ℝ := fun x => b + m * x
    (∀ s : ℝ, 0 < s →
      0 < mmRate V KM s ∧ s / mmRate V KM s = b + m * s) ∧
    (∀ x y : ℝ,
      (∃ s : ℝ, 0 < s ∧ x = s ∧ y = s / mmRate V KM s) ↔
        0 < x ∧ y = line x) ∧
    (∀ x₁ x₂ : ℝ, line x₂ - line x₁ = m * (x₂ - x₁)) ∧
    line 0 = b ∧
    (∀ x : ℝ, line x = 0 ↔ x = a) ∧
    (∀ s : ℝ, 0 < s → 1 / mmRate V KM s = m + b * (1 / s)) := by
  refine ⟨fun s hs => ⟨mmRate_pos hV hKM hs, hanesWoolf_eq hV hKM hs⟩,
    fun x y => mem_line_iff hV hKM,
    fun x₁ x₂ => (by ring : (KM / V + 1 / V * x₂) - (KM / V + 1 / V * x₁) = 1 / V * (x₂ - x₁)),
    (by ring : KM / V + 1 / V * (0 : ℝ) = KM / V),
    fun x => line_eq_zero_iff hV,
    fun s hs => by
      have hV' : V ≠ 0 := ne_of_gt hV
      have hs' : s ≠ 0 := ne_of_gt hs
      have hVs : V * s ≠ 0 := mul_ne_zero hV' hs'
      have hKMs : KM + s ≠ 0 := ne_of_gt (add_pos hKM hs)
      have h : 1 / mmRate V KM s = 1 / V + KM / V * (1 / s) := by
        unfold mmRate
        field_simp
        ring
      exact h⟩

end Domains.Biology.Dynamics.HanesWoolf
