/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fisher's reproductive value

For a continuous life table with positive survival normalized at birth, survival derivative
`l' = -μ l` on nonnegative ages for continuous `μ`, continuous nonnegative fecundity vanishing
past a positive age, and intrinsic rate satisfying the characteristic equation, Fisher's
reproductive value at birth is one and its balance equation holds at every positive age.
Fecundity truncation makes the moving tail integral locally an integral to a fixed endpoint;
this includes ages at and past the fecundity cutoff.

## References

* R. A. Fisher, *The Genetical Theory of Natural Selection*, Clarendon Press, Oxford (1930),
  chapter II, pp. 26–27 (characteristic equation) and the section “Reproductive value”,
  pp. 27–30 (value at birth and the differentiation on p. 30).
  https://archive.org/details/geneticaltheoryo00fishuoft
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped Topology

namespace WantedExt.Biology.Ecology.FisherReproductiveValueWanted

/-- Fisher's **reproductive value** at age `x`:
`v(x) = (e^{rx} / l(x)) ∫_x^∞ e^{-ry} l(y) b(y) dy`. -/
noncomputable def reproductiveValue (l b : ℝ → ℝ) (r x : ℝ) : ℝ :=
  exp (r * x) / l x * ∫ y in Ioi x, exp (-(r * y)) * l y * b y

/-- Standing hypotheses on a **continuous life table** with last reproductive age `ω > 0`:
`pos_omega` requires `0 < ω`, survival `l` is positive on `[0, ∞)` with `l(0) = 1` and `l' = -μ l`
there (`μ` continuous), fecundity `b` is continuous and nonnegative on `[0, ∞)` and vanishes after
`ω`, and `r` is the root of the characteristic equation `∫_0^∞ e^{-rx} l(x) b(x) dx = 1`. -/
structure IsLifeTable (l μ b : ℝ → ℝ) (ω r : ℝ) : Prop where
  pos_omega : 0 < ω
  l_zero : l 0 = 1
  l_pos : ∀ x, 0 ≤ x → 0 < l x
  continuousOn_mu : ContinuousOn μ (Ici 0)
  hasDerivWithinAt_l : ∀ x, 0 ≤ x → HasDerivWithinAt l (-(μ x * l x)) (Ici 0) x
  continuousOn_b : ContinuousOn b (Ici 0)
  b_nonneg : ∀ x, 0 ≤ x → 0 ≤ b x
  b_eq_zero : ∀ x, ω < x → b x = 0
  char_eq : ∫ x in Ioi 0, exp (-(r * x)) * l x * b x = 1

end WantedExt.Biology.Ecology.FisherReproductiveValueWanted

namespace Domains.Biology.Ecology.FisherReproductiveValue

open WantedExt.Biology.Ecology.FisherReproductiveValueWanted (reproductiveValue)

/-- **Finite-endpoint formula for reproductive value.** At age `x ≤ R`, the tail integral in
Fisher's reproductive value may be taken over `x..R` if fecundity vanishes strictly above `R`. -/
theorem reproductiveValue_eq_intervalIntegral {l b : ℝ → ℝ} {r x R : ℝ}
    (hxR : x ≤ R) (hR : ∀ y, R < y → b y = 0) :
    reproductiveValue l b r x =
      exp (r * x) / l x * ∫ y in x..R, exp (-(r * y)) * l y * b y := by
  rw [reproductiveValue, intervalIntegral.integral_of_le hxR]
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro y hy
  have hyR : R < y := lt_of_not_ge fun hle => hy.2 ⟨hy.1, hle⟩
  rw [hR y hyR, mul_zero]

end Domains.Biology.Ecology.FisherReproductiveValue

namespace WantedExt.Biology.Ecology.FisherReproductiveValueWanted

open Domains.Biology.Ecology.FisherReproductiveValue (reproductiveValue_eq_intervalIntegral)

/-- **Normalization and balance equation of reproductive value** (Fisher 1930, ch. II). Under
the continuous life-table assumptions `IsLifeTable l μ b ω r` (`ω > 0`, `l(0) = 1`, `l > 0` on
`[0, ∞)` with `l' = -μ l`, continuous `μ`, continuous `b ≥ 0` vanishing after `ω`, and
`∫_0^∞ e^{-rx} l(x) b(x) dx = 1`), we have `v(0) = 1`, and for every `x > 0`,
`v'(x) = (μ(x) + r) v(x) - b(x) v(0)`.

Source: Fisher (1930), ch. II, pp. 27, 30. -/
theorem reproductiveValue_zero_and_hasDerivAt {l μ b : ℝ → ℝ} {ω r : ℝ}
    (h : IsLifeTable l μ b ω r) :
    reproductiveValue l b r 0 = 1 ∧
      ∀ x, 0 < x → HasDerivAt (reproductiveValue l b r)
        ((μ x + r) * reproductiveValue l b r x - b x * reproductiveValue l b r 0) x := by
  have hv0 : reproductiveValue l b r 0 = 1 := by
    simp [reproductiveValue, h.l_zero, h.char_eq]
  refine ⟨hv0, fun x hx => ?_⟩
  let f (y : ℝ) : ℝ := exp (-(r * y)) * l y * b y
  have hlcont : ContinuousOn l (Ici 0) :=
    fun y hy => (h.hasDerivWithinAt_l y hy).continuousWithinAt
  have hexp : Continuous (fun y : ℝ => exp (-(r * y))) :=
    continuous_exp.comp (continuous_const.mul continuous_id).neg
  have hfcont : ContinuousOn f (Ici 0) :=
    (hexp.continuousOn.mul hlcont).mul h.continuousOn_b
  have hpos : Ici (0 : ℝ) ∈ 𝓝 x := Ici_mem_nhds hx
  let R := max x ω + 1
  have hxR : x < R := lt_add_of_le_of_pos (le_max_left x ω) zero_lt_one
  have hωR : ω < R := lt_add_of_le_of_pos (le_max_right x ω) zero_lt_one
  have hR (y : ℝ) (hy : R < y) : b y = 0 := h.b_eq_zero y (hωR.trans hy)
  have hfIcc : ContinuousOn f (Icc x R) := hfcont.mono fun _ hy => hx.le.trans hy.1
  have hint : IntervalIntegrable f volume x R := hfIcc.intervalIntegrable_of_Icc hxR.le
  have hmeas : StronglyMeasurableAtFilter f (𝓝 x) :=
    ⟨Ici 0, hpos, hfcont.aestronglyMeasurable measurableSet_Ici⟩
  have htail : HasDerivAt (fun y => ∫ t in y..R, f t) (-f x) x :=
    intervalIntegral.integral_hasDerivAt_left hint hmeas (hfcont.continuousAt hpos)
  have hl : HasDerivAt l (-(μ x * l x)) x :=
    (h.hasDerivWithinAt_l x hx.le).hasDerivAt hpos
  have hlne : l x ≠ 0 := (h.l_pos x hx.le).ne'
  have he : HasDerivAt (fun y => exp (r * y)) (exp (r * x) * r) x := by
    simpa using ((hasDerivAt_id x).const_mul r).exp
  have hweight : HasDerivAt (fun y => exp (r * y) / l y)
      ((μ x + r) * (exp (r * x) / l x)) x := by
    convert he.div hl hlne using 1
    field_simp
    ring
  have hcancel : exp (r * x) / l x * (-f x) = -b x := by
    dsimp [f]
    rw [Real.exp_neg]
    field_simp
  rw [hv0, mul_one, reproductiveValue_eq_intervalIntegral hxR.le hR]
  apply HasDerivAt.congr_of_eventuallyEq _
    (Filter.Eventually.mono (Iio_mem_nhds hxR) fun y hy =>
      reproductiveValue_eq_intervalIntegral (le_of_lt hy) hR)
  convert hweight.mul htail using 1
  change (μ x + r) * (exp (r * x) / l x * ∫ t in x..R, f t) - b x = _
  rw [hcancel]
  ring

end WantedExt.Biology.Ecology.FisherReproductiveValueWanted
