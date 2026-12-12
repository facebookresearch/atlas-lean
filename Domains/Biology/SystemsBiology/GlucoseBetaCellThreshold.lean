/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Glucose threshold for the three-phase β-cell cycle

The cell-cycle equations admit a complete classification at fixed glucose: away from the
threshold only the zero cell population is stationary, and at the threshold the stationary
populations form a line. The blood and storage balances below are necessary component equations
for a full steady state; on their own they assert neither existence nor stability of that state.
-/

@[expose] public section

namespace GlucoseBetaCell

/-- For real basal transition rate `p₁`, apoptosis rate `p₄` and glucose sensitivity `p₅`,
the threshold is `(p₄ - p₁) / (p₁ * p₅)`. Its rate-comparison interpretation requires positive
`p₁` and `p₅`; if the denominator is zero this totalized expression is zero.

Sources: Gallenberger, zu Castell, Hense and Kuttler (2012), doi:10.1186/1742-4682-9-46, Eq. (12).
-/
noncomputable def threshold (p₁ p₄ p₅ : ℝ) : ℝ := (p₄ - p₁) / (p₁ * p₅)

/-- For real rates `p₁` through `p₅`, glucose `g`, and phase populations `b, s, m`,
stationarity of the cell cycle means all three velocities vanish: `2 p₃ m - (a + p₄) b = 0`,
`a b - p₂ s = 0`, and `p₂ s - p₃ m = 0`, where `a = p₁ (1 + p₅ g)`.

Sources: Gallenberger, zu Castell, Hense and Kuttler (2012), doi:10.1186/1742-4682-9-46, Eq. (1).
-/
def IsCycleEquilibrium (p₁ p₂ p₃ p₄ p₅ g b s m : ℝ) : Prop :=
  2 * p₃ * m - (p₁ * (1 + p₅ * g) + p₄) * b = 0 ∧
    p₁ * (1 + p₅ * g) * b - p₂ * s = 0 ∧ p₂ * s - p₃ * m = 0

/-- For positive basal transition rate `p₁` and sensitivity `p₅`, and real apoptosis rate `p₄`
and glucose `g`, the transition rate is below, equal to, or above the apoptosis rate exactly
when glucose is below, equal to, or above the threshold, respectively.

Sources: Gallenberger, zu Castell, Hense and Kuttler (2012), doi:10.1186/1742-4682-9-46,
Eqs. (12)–(14). -/
theorem rate_comparisons {p₁ p₅ : ℝ} (h₁ : 0 < p₁) (h₅ : 0 < p₅) (p₄ g : ℝ) :
    (p₁ * (1 + p₅ * g) < p₄ ↔ g < threshold p₁ p₄ p₅) ∧
    (p₁ * (1 + p₅ * g) = p₄ ↔ g = threshold p₁ p₄ p₅) ∧
    (p₄ < p₁ * (1 + p₅ * g) ↔ threshold p₁ p₄ p₅ < g) := by
  have hd := mul_pos h₁ h₅
  simp only [threshold, lt_div_iff₀ hd, eq_div_iff hd.ne', div_lt_iff₀ hd]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro h <;> linarith only [h]

/-- For positive `p₁, p₅`, nonzero phase transition rates `p₂, p₃`, and real `p₄, g, b, s, m`,
the cycle is stationary exactly when all populations are zero, or glucose equals the threshold
and `s = p₄ b / p₂`, `m = p₄ b / p₃`. These alternatives overlap at the zero population when
glucose is at threshold; restricting `b` to nonnegative values gives the nonnegative ray for
positive rates.

Sources: Gallenberger, zu Castell, Hense and Kuttler (2012), doi:10.1186/1742-4682-9-46,
Eqs. (1), (11), (12), (16); the equivalence over real populations is derived here. -/
theorem isCycleEquilibrium_iff {p₁ p₂ p₃ p₅ : ℝ} (h₁ : 0 < p₁) (h₂ : p₂ ≠ 0)
    (h₃ : p₃ ≠ 0) (h₅ : 0 < p₅) (p₄ g b s m : ℝ) :
    IsCycleEquilibrium p₁ p₂ p₃ p₄ p₅ g b s m ↔
      (b = 0 ∧ s = 0 ∧ m = 0) ∨
      (g = threshold p₁ p₄ p₅ ∧ s = p₄ * b / p₂ ∧ m = p₄ * b / p₃) := by
  have ht := (rate_comparisons h₁ h₅ p₄ g).2.1
  constructor
  · rintro ⟨hb, hs, hm⟩
    have h : (p₁ * (1 + p₅ * g) - p₄) * b = 0 := by
      linear_combination hb + 2 * hs + 2 * hm
    rcases mul_eq_zero.mp h with hr | hz
    · have ha := sub_eq_zero.mp hr
      rw [ha] at hs
      exact Or.inr ⟨ht.mp ha, (eq_div_iff h₂).2 (by linear_combination -hs),
        (eq_div_iff h₃).2 (by linear_combination -hs - hm)⟩
    · have hsz : s = 0 := by simpa [hz, h₂] using hs
      exact Or.inl ⟨hz, hsz, by simpa [hsz, h₃] using hm⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hg, hs, hm⟩)
    · simp [IsCycleEquilibrium]
    · have hs' := (eq_div_iff h₂).1 hs
      have hm' := (eq_div_iff h₃).1 hm
      unfold IsCycleEquilibrium
      rw [ht.mpr hg]
      exact ⟨by linear_combination 2 * hm', by linear_combination -hs',
        by linear_combination hs' - hm'⟩

/-- For real glucose `g ≠ 0`, insulin sensitivity `p₈ ≠ 0`, blood volume `bv ≠ 0`, and secretion
rate `p₉ ≠ 0`, with real production `p₆`, effectiveness `p₇`, clearance `p₁₀`, insulin `i` and
releasable pool `x₁`, the two blood velocities vanish exactly when
`i = (p₆ - p₇ g) / (p₈ g)` and `x₁ = bv p₁₀ i / p₉`.

Sources: Gallenberger, zu Castell, Hense and Kuttler (2012), doi:10.1186/1742-4682-9-46,
Eqs. (2), (3), (16). -/
theorem blood_balance_iff {g p₈ p₉ bv : ℝ} (hg : g ≠ 0) (h₈ : p₈ ≠ 0) (h₉ : p₉ ≠ 0)
    (hv : bv ≠ 0) (p₆ p₇ p₁₀ i x₁ : ℝ) :
    (p₆ - (p₇ + p₈ * i) * g = 0 ∧ p₉ / bv * x₁ - p₁₀ * i = 0) ↔
      i = (p₆ - p₇ * g) / (p₈ * g) ∧ x₁ = bv * p₁₀ * i / p₉ := by
  rw [eq_div_iff (mul_ne_zero h₈ hg), eq_div_iff h₉]
  have hc := div_mul_cancel₀ p₉ hv
  constructor
  · rintro ⟨hG, hI⟩
    exact ⟨by linear_combination -hG, by linear_combination bv * hI - x₁ * hc⟩
  · rintro ⟨hi, hx⟩
    refine ⟨by linear_combination -hi, ?_⟩
    apply mul_left_cancel₀ hv
    rw [mul_zero]
    linear_combination hx + x₁ * hc

/-- Suppose `p₁, p₅, p₈ > 0`, `p₂, p₃, p₉, bv ≠ 0`, the apoptosis rate `p₄` exceeds `p₁`,
`p₆ > p₇ ĝ` at the threshold `ĝ`, and the functioning cell mass `b` is nonzero. If the three
cell-cycle and two blood velocities vanish, glucose equals `ĝ`, insulin is positive and equals
`(p₆ - p₇ ĝ) / (p₈ ĝ)`, the releasable pool is `bv p₁₀ i / p₉`, and the other two phase
populations are `p₄ b / p₂` and `p₄ b / p₃`. The remaining quantities are real. No existence
of a steady state of the storage equations is assumed or concluded.

Sources: Gallenberger, zu Castell, Hense and Kuttler (2012), doi:10.1186/1742-4682-9-46,
Eqs. (1)–(3), (12), (16); the assertion of positive insulin follows from the two inequalities. -/
theorem nonzero_cell_steady_coordinates {p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ bv g b s m i x₁ : ℝ}
    (h₁ : 0 < p₁) (h₂ : p₂ ≠ 0) (h₃ : p₃ ≠ 0) (h₄ : p₁ < p₄) (h₅ : 0 < p₅)
    (h₆ : p₇ * threshold p₁ p₄ p₅ < p₆) (h₈ : 0 < p₈) (h₉ : p₉ ≠ 0) (hv : bv ≠ 0)
    (hb : b ≠ 0) (hc : IsCycleEquilibrium p₁ p₂ p₃ p₄ p₅ g b s m)
    (hG : p₆ - (p₇ + p₈ * i) * g = 0) (hI : p₉ / bv * x₁ - p₁₀ * i = 0) :
    g = threshold p₁ p₄ p₅ ∧ 0 < i ∧ i = (p₆ - p₇ * g) / (p₈ * g) ∧
      x₁ = bv * p₁₀ * i / p₉ ∧ s = p₄ * b / p₂ ∧ m = p₄ * b / p₃ := by
  rcases (isCycleEquilibrium_iff h₁ h₂ h₃ h₅ p₄ g b s m).mp hc with hz | ⟨hg, hs, hm⟩
  · exact (hb hz.1).elim
  · subst g
    have hpos : 0 < threshold p₁ p₄ p₅ := div_pos (sub_pos.mpr h₄) (mul_pos h₁ h₅)
    obtain ⟨hi, hx⟩ := (blood_balance_iff hpos.ne' h₈.ne' h₉ hv p₆ p₇ p₁₀ i x₁).mp ⟨hG, hI⟩
    exact ⟨rfl, hi.symm ▸ div_pos (sub_pos.mpr h₆) (mul_pos h₈ hpos), hi, hx, hs, hm⟩

/-- At zero glucose velocity, fix real transition and provision coefficients `u₁, u₂, u₃, u₄`
with `u₂ ≠ 0`, secretion `p₉`, nonzero relaxation rate `p₁₁`, functioning mass `b`, two pools
`x₁, x₂`, provision `p` and Hill value `p∞`. The three storage velocities vanish exactly when
provision equals `p∞`, total provision `(u₃ + u₄) b p∞` balances secretion `p₉ x₁`, and
`x₂ = (u₁ x₁ + u₄ b p∞) / u₂`. The coefficients here are their values at the fixed glucose;
the result does not assign a value to an undefined transition coefficient.

Sources: Gallenberger, zu Castell, Hense and Kuttler (2012), doi:10.1186/1742-4682-9-46,
Eqs. (5), (9); the balance equivalence is derived here. -/
theorem storage_balance_iff {u₂ p₁₁ : ℝ} (h₂ : u₂ ≠ 0) (h₁₁ : p₁₁ ≠ 0)
    (u₁ u₃ u₄ p₉ b x₁ x₂ p pInf : ℝ) :
    (-(u₁ + p₉) * x₁ + u₂ * x₂ + u₃ * b * p = 0 ∧
      u₁ * x₁ - u₂ * x₂ + u₄ * b * p = 0 ∧ p₁₁ * (pInf - p) = 0) ↔
      p = pInf ∧ (u₃ + u₄) * b * pInf = p₉ * x₁ ∧ x₂ = (u₁ * x₁ + u₄ * b * pInf) / u₂ := by
  rw [eq_div_iff h₂]
  constructor
  · rintro ⟨ha, hb, hc⟩
    have hp := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left h₁₁)
    subst pInf
    exact ⟨rfl, by linear_combination ha + hb, by linear_combination -hb⟩
  · rintro ⟨rfl, hmass, hx⟩
    exact ⟨by linear_combination hmass + hx, by linear_combination -hx, by simp⟩

end GlucoseBetaCell
