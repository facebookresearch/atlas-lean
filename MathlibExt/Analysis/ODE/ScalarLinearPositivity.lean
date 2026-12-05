/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Positivity criteria for scalar functions on a half-line

Let `d` solve the scalar linear equation `d' = g(t) d` on `[0, ∞)`, with two-sided derivatives,
and `d(0) > 0`. If the coefficient `g` is continuous wherever `d` is nonnegative, then `d` stays
positive. The coefficient need not be continuous where `d < 0`: in a population model,
`g(t) = G(d(t), …)` may involve a quotient that is singular at some negative density.

A second criterion needs no equation: a function that is nonnegative on `[0, ∞)` is positive at
every time `t > 0` at which, were it zero, its derivative would be positive. In a population
model this shows that a density starting at `0` becomes positive at once when its inflow there is
positive.

A third criterion needs only a linear lower bound: if `u' ≥ -k u` on `[0, ∞)`, with derivatives
taken within `[0, ∞)`, and `u(0) > 0`, then `u` stays positive. In a population model this applies
to a density whose inflow is nonnegative and whose outflow is proportional to it.

## Main results

* `MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul`: the first statement
  above.
* `MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_nonneg_of_hasDerivAt`: the second.
* `MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt`: the third.

## Implementation notes

Up to the first zero `τ` of `d` the solution is nonnegative, so `g` is continuous on `[0, τ]`, and
the uniqueness theorem `MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul` makes `d` vanish on all of
`[0, τ]`, against `d(0) > 0`.
`MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul` reaches the same
conclusion from one-sided derivatives, for a coefficient continuous on all of `[0, ∞)`; neither
result contains the other.

For the second criterion, a zero of the function at `t > 0` is a local minimum, where the
derivative vanishes by Fermat's theorem `IsLocalMin.hasDerivAt_eq_zero`. For the third,
`e^{k t} u(t)` is nondecreasing on `[0, ∞)`, by
`MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le`.
`MathlibExt.Analysis.ODE.LocalExponentialStability.mul_exp_le_of_hasDerivAt` gives the bound
`u(t) ≥ u(0) e^{k t}` under `u' ≥ k u` where `u > 0`, but asks for two-sided derivatives, including
at `0`; the third criterion takes derivatives within `[0, ∞)`, as for a solution of an ODE on
`[0, ∞)`.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace MathlibExt.Analysis.ODE.ScalarLinearPositivity

/-- **Positive solutions of `d' = g d` with `g` continuous where `d ≥ 0`.** Let `d g : ℝ → ℝ` be
such that `d` has derivative `g t * d t` at every `t ≥ 0`, and `g` is continuous within `[0, ∞)`
at every `t ≥ 0` with `d t ≥ 0`. If `d 0 > 0`, then `d t > 0` for every `t ≥ 0`.

Source: derived here, by the argument of `BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul`,
which assumes `g` continuous on `[0, ∞)`, applied up to the first zero of `d`. -/
theorem pos_of_hasDerivAt_eq_mul {d g : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt d (g t * d t) t)
    (hg : ∀ t, 0 ≤ t → 0 ≤ d t → ContinuousWithinAt g (Ici 0) t) (h0 : 0 < d 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < d t := by
  have hc : ContinuousOn d (Ici 0) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  by_contra hneg
  push Not at hneg
  set Z : Set ℝ := Icc 0 t ∩ d ⁻¹' Iic 0 with hZ
  have hZc : IsCompact Z := isCompact_Icc.of_isClosed_subset
    ((hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    inter_subset_left
  have hτZ : sInf Z ∈ Z := hZc.sInf_mem ⟨t, ⟨ht, le_rfl⟩, hneg⟩
  set τ := sInf Z with hτ
  -- before `τ`, `d` is positive
  have hbefore : ∀ s ∈ Ico 0 τ, 0 < d s := by
    intro s hs
    by_contra hns
    push Not at hns
    exact absurd (csInf_le hZc.bddBelow ⟨⟨hs.1, hs.2.le.trans hτZ.1.2⟩, hns⟩) (not_le.mpr hs.2)
  have hτpos : 0 < τ := by
    rcases hτZ.1.1.eq_or_lt with h | h
    · exact absurd (h ▸ hτZ.2 : d 0 ≤ 0) (not_le.mpr h0)
    · exact h
  have hτ0 : d τ = 0 := by
    refine le_antisymm hτZ.2 (ge_of_tendsto
      ((hd τ hτZ.1.1).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio τ))) ?_)
    filter_upwards [Ioo_mem_nhdsLT hτpos] with s hs
    exact (hbefore s ⟨hs.1.le, hs.2⟩).le
  have hnn : ∀ s ∈ Icc 0 τ, 0 ≤ d s := fun s hs => by
    rcases hs.2.lt_or_eq with h | h
    · exact (hbefore s ⟨hs.1, h⟩).le
    · rw [h, hτ0]
  -- on `[0, τ]` the coefficient is continuous, so `d` vanishes there
  have hgc : ContinuousOn g (Icc 0 τ) := fun s hs =>
    (hg s hs.1 (hnn s hs)).mono Icc_subset_Ici_self
  exact h0.ne' (MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Icc hgc
    (fun s hs => hd s hs.1) ⟨hτpos.le, le_rfl⟩ hτ0 0 ⟨le_rfl, hτpos.le⟩)

/-- **Positivity where a zero would have a positive derivative.** Let `x : ℝ → ℝ` be nonnegative
on `[0, ∞)` and have derivative `d` at a time `t > 0`. If `d > 0` whenever `x t = 0`, then
`x t > 0`.

Source: derived here, from Fermat's theorem `IsLocalMin.hasDerivAt_eq_zero`: a zero of `x` at
`t > 0` is a local minimum of `x`. -/
theorem pos_of_nonneg_of_hasDerivAt {x : ℝ → ℝ} {d t : ℝ} (hx : ∀ τ, 0 ≤ τ → 0 ≤ x τ)
    (hd : HasDerivAt x d t) (ht : 0 < t) (hpos : x t = 0 → 0 < d) : 0 < x t := by
  refine (hx t ht.le).lt_of_ne fun h0 => (hpos h0.symm).ne' ?_
  have hmin : IsLocalMin x t := Filter.eventually_of_mem (Ioi_mem_nhds ht) fun u hu => by
    rw [← h0]
    exact hx u (le_of_lt hu)
  exact hmin.hasDerivAt_eq_zero hd

/-- **Positivity under a linear lower bound on the derivative.** Let `u u' : ℝ → ℝ` and `k : ℝ`,
with `u` having derivative `u' t` within `[0, ∞)` at every `t ≥ 0`. If `u' t ≥ -k u t` for every
`t ≥ 0` and `u 0 > 0`, then `u t > 0` for every `t ≥ 0`.

Source: derived here: `e^{k t} u(t)` is nondecreasing on `[0, ∞)`. -/
theorem pos_of_neg_mul_le_hasDerivWithinAt {u u' : ℝ → ℝ} {k : ℝ}
    (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (u' t) (Ici 0) t)
    (hk : ∀ t, 0 ≤ t → -(k * u t) ≤ u' t) (h0 : 0 < u 0) {t : ℝ} (ht : 0 ≤ t) : 0 < u t := by
  have hw : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => -(Real.exp (k * s) * u s))
      (-(Real.exp (k * s) * (k * u s + u' s))) (Ici 0) s := fun s hs => by
    have h1 : HasDerivAt (fun s => Real.exp (k * s)) (Real.exp (k * s) * k) s := by
      simpa using ((hasDerivAt_id s).const_mul k).exp
    have := (h1.hasDerivWithinAt.mul (hu s hs)).neg
    convert this using 1
    ring
  have hmono := MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le (c := 0) le_rfl ht hw
    fun τ hτ => by
      have := mul_nonneg (Real.exp_pos (k * τ)).le (show 0 ≤ k * u τ + u' τ by linarith [hk τ hτ.1])
      linarith
  have he := Real.exp_pos (k * t)
  simp only [mul_zero, Real.exp_zero, one_mul, zero_mul, sub_zero] at hmono
  by_contra hcon
  push Not at hcon
  nlinarith

end MathlibExt.Analysis.ODE.ScalarLinearPositivity
