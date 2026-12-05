/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Nonnegative solutions of scalar linear equations with a sign-restricted forcing

Let `d` satisfy `d' = g(t) d + h(t)` on `[0, ∞)`, with two-sided derivatives, a coefficient `g`
continuous on `[0, ∞)`, and a forcing `h` that vanishes at every time where `d ≤ 0`. If
`d(0) ≥ 0`, then `d` stays nonnegative. The forcing may have either sign where `d > 0`: in a
population model, `h` can be a loss term such as `-c max (d, 0)ʳ` (`0 < r < 1`), which is not of
the form `g(t) d` with `g` bounded and can drive `d` to `0` in finite time, but not below `0`.

## Main results

* `MathlibExt.Analysis.ODE.ScalarLinearNonnegativity.nonneg_of_hasDerivAt_eq_mul_add`: the
  statement above.

## Implementation notes

If `d(t) < 0`, let `τ` be the last time in `[0, t]` with `d(τ) ≥ 0`. Then `d(τ) = 0` and `d ≤ 0`
on `[τ, t]`, where the forcing vanishes, so the uniqueness theorem
`MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul` makes `d` vanish on `[τ, t]`, against `d(t) < 0`.

`MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul` proves strict positivity
for `d' = g(t) d` without forcing, from `d(0) > 0`, with `g` continuous only where `d ≥ 0`. Neither
result contains the other: that one allows a coefficient that is discontinuous where `d < 0` but
no forcing, this one allows the forcing `h` but needs `g` continuous on all of `[0, ∞)` and gives
only nonnegativity.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace MathlibExt.Analysis.ODE.ScalarLinearNonnegativity

/-- **Nonnegative solutions of `d' = g d + h` with `h = 0` where `d ≤ 0`.** Let `d g h : ℝ → ℝ`
be such that `d` has derivative `g t * d t + h t` at every `t ≥ 0`, `g` is continuous on
`[0, ∞)`, and `h t = 0` at every `t ≥ 0` with `d t ≤ 0`. If `d 0 ≥ 0`, then `d t ≥ 0` for every
`t ≥ 0`.

Source: derived here, from the uniqueness theorem `MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul`
applied after the last time at which `d ≥ 0`. -/
theorem nonneg_of_hasDerivAt_eq_mul_add {d g h : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt d (g t * d t + h t) t) (hg : ContinuousOn g (Ici 0))
    (hh : ∀ t, 0 ≤ t → d t ≤ 0 → h t = 0) (h0 : 0 ≤ d 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ d t := by
  have hc : ContinuousOn d (Ici 0) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  by_contra hneg
  push Not at hneg
  set Z : Set ℝ := Icc 0 t ∩ d ⁻¹' Ici 0 with hZ
  have hZc : IsCompact Z := isCompact_Icc.of_isClosed_subset
    ((hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    inter_subset_left
  have hτZ : sSup Z ∈ Z := hZc.sSup_mem ⟨0, ⟨le_rfl, ht⟩, h0⟩
  set τ := sSup Z with hτ
  have hτt : τ < t := lt_of_le_of_ne hτZ.1.2 fun h => by
    have := hτZ.2
    rw [h] at this
    exact absurd (show 0 ≤ d t from this) (not_le.mpr hneg)
  -- after `τ`, `d` is negative
  have hafter : ∀ s ∈ Ioc τ t, d s < 0 := by
    intro s hs
    by_contra hns
    push Not at hns
    exact absurd (le_csSup hZc.bddAbove ⟨⟨hτZ.1.1.trans hs.1.le, hs.2⟩, hns⟩)
      (not_le.mpr hs.1)
  have hτ0 : d τ = 0 := by
    refine le_antisymm (le_of_tendsto
      ((hd τ hτZ.1.1).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi τ))) ?_)
      hτZ.2
    filter_upwards [Ioo_mem_nhdsGT hτt] with s hs
    exact (hafter s ⟨hs.1, hs.2.le⟩).le
  -- on `[τ, t]` the forcing vanishes, so `d` solves `d' = g d` there and vanishes
  have hlin : ∀ s ∈ Icc τ t, HasDerivAt d (g s * d s) s := by
    intro s hs
    have hs0 : 0 ≤ s := hτZ.1.1.trans hs.1
    have hds : d s ≤ 0 := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h, hτ0]
      · exact (hafter s ⟨h, hs.2⟩).le
    simpa [hh s hs0 hds] using hd s hs0
  have hgc : ContinuousOn g (Icc τ t) := hg.mono fun s hs => hτZ.1.1.trans hs.1
  exact hneg.ne (MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Icc hgc hlin
    ⟨le_rfl, hτt.le⟩ hτ0 t ⟨hτt.le, le_rfl⟩)

end MathlibExt.Analysis.ODE.ScalarLinearNonnegativity
