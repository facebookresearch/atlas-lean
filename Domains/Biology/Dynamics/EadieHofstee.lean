/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Set.Monotone
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Monotone.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.NhdsWithin

/-!
# Eadie–Hofstee form of the Michaelis–Menten rate law

For `V > 0` and `KM > 0`, the Michaelis–Menten rate `v(s) = V * s / (KM + s)`
(`MathlibExt.Biology.Dynamics.MichaelisMenten.mmRate`) satisfies the Eadie–Hofstee identity
`v(s) = V - KM * (v(s) / s)` for every `s > 0`: plotted as `v` against `v / s`, the rate law is
the open segment of the line `y = V - KM * x` with `0 < x < V / KM`.

This file proves `mmRate_eadieHofstee`, formerly the wanted statement
`WantedExt.Biology.EadieHofsteeWanted.mmRate_eadieHofstee`: the identity above;
the exact description of the plotted points `(v(s) / s, v(s))`, `s > 0`, as that open segment;
the strict decrease of `v(s) / s` and the strict increase of `v(s)` on `s > 0` (the latter from
`mmRate_strictMono`); the limits `(V / KM, 0)` at `0⁺` and `(0, V)` at `∞` (the second component
at `∞` from `tendsto_mmRate`); and the slope `-KM` and intercepts `V` and `V / KM` of the
supporting line, whose endpoints are limiting points excluded from the segment.

## References

* J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten kinetic
  constants from various linear transformations", Journal of Biological Chemistry 240(2)
  (1965), 863–869, Equation 1a, https://www.jbc.org/article/S0021-9258(17)45254-9/pdf.
* B. H. J. Hofstee, Science 116 (1952), 329, cited there for this plot.
-/

@[expose] public section

namespace Domains.Biology.EadieHofstee

open Filter Topology Set
open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- For `s ≠ 0`, dividing the rate law by `s` cancels it: `v(s) / s = V / (KM + s)`. -/
private lemma mmRate_div (V KM s : ℝ) (hs : s ≠ 0) :
    mmRate V KM s / s = V / (KM + s) := by
  unfold mmRate
  rw [div_div, mul_div_mul_right _ _ hs]

/-- The Eadie–Hofstee identity: for `KM > 0` and `s > 0`, `v(s) = V - KM * (v(s) / s)`. -/
private lemma eadieHofstee_identity (V KM s : ℝ) (hK : 0 < KM) (hs : 0 < s) :
    mmRate V KM s = V - KM * (mmRate V KM s / s) := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hKs : KM + s ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hK hs.le)
  rw [mmRate_div V KM s hs0]
  unfold mmRate
  field_simp
  ring

/-- For `V > 0` and `KM > 0`, the plotted points `(v(s) / s, v(s))` with `s > 0` are exactly
the points of `y = V - KM * x` with `0 < x < V / KM`; the reverse direction uses
`s = V / x - KM`. -/
private lemma eadieHofstee_mem_range (V KM x y : ℝ) (hV : 0 < V) (hK : 0 < KM) :
    (∃ s : ℝ, 0 < s ∧ x = mmRate V KM s / s ∧ y = mmRate V KM s) ↔
      y = V - KM * x ∧ 0 < x ∧ x < V / KM := by
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hKs : 0 < KM + s := add_pos_of_pos_of_nonneg hK hs.le
    have hdiv : mmRate V KM s / s = V / (KM + s) := mmRate_div V KM s hs0
    refine ⟨eadieHofstee_identity V KM s hK hs, ?_, ?_⟩
    · rw [hdiv]; exact div_pos hV hKs
    · rw [hdiv]
      exact div_lt_div_of_pos_left hV hK (by linarith)
  · rintro ⟨hy, hx0, hxlt⟩
    have hV0 : V ≠ 0 := ne_of_gt hV
    have hK0 : KM ≠ 0 := ne_of_gt hK
    have hx0' : x ≠ 0 := ne_of_gt hx0
    have hxlt' : x * KM < V := (lt_div_iff₀ hK).mp hxlt
    have hVx : KM < V / x := (lt_div_iff₀ hx0).mpr (by linarith)
    have hs : 0 < V / x - KM := by linarith
    have hs0 : V / x - KM ≠ 0 := ne_of_gt hs
    have hKs : KM + (V / x - KM) = V / x := by ring
    have hVx0 : V / x ≠ 0 := ne_of_gt (lt_trans hK hVx)
    refine ⟨V / x - KM, hs, ?_, ?_⟩
    · rw [mmRate_div V KM _ hs0, hKs]
      field_simp
    · have hmm : mmRate V KM (V / x - KM) = V - KM * x := by
        unfold mmRate
        rw [hKs]
        field_simp
      rw [hy]
      exact hmm.symm

/-- For `V > 0` and `KM > 0`, `v(s) / s` is strictly decreasing on `s > 0`. -/
private lemma mmRate_div_strictAntiOn (V KM : ℝ) (hV : 0 < V) (hK : 0 < KM) :
    StrictAntiOn (fun s : ℝ => mmRate V KM s / s) (Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  change mmRate V KM b / b < mmRate V KM a / a
  rw [mmRate_div V KM b hb0, mmRate_div V KM a ha0]
  exact div_lt_div_of_pos_left hV (add_pos_of_pos_of_nonneg hK ha.le) (by linarith)

/-- For `V > 0` and `KM > 0`, `v` is strictly increasing on `s > 0`, from `mmRate_strictMono`
on `Ici 0`. -/
private lemma mmRate_strictMono_Ioi (V KM : ℝ) (hV : 0 < V) (hK : 0 < KM) :
    StrictMonoOn (mmRate V KM) (Ioi 0) :=
  (mmRate_strictMono hV hK).mono Ioi_subset_Ici_self

/-- For `KM > 0`, the plotted curve tends to `(V / KM, 0)` as `s → 0⁺`, by continuity of
`V / (KM + s)` and `V * s / (KM + s)` at `0`. -/
private lemma eadieHofstee_tendsto_zero (V KM : ℝ) (hK : 0 < KM) :
    Tendsto (fun s : ℝ => (mmRate V KM s / s, mmRate V KM s))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (V / KM, 0)) := by
  have hK0 : KM ≠ 0 := ne_of_gt hK
  have hdiv : Tendsto (fun s : ℝ => mmRate V KM s / s) (nhdsWithin 0 (Ioi 0)) (𝓝 (V / KM)) := by
    have hden : ContinuousAt (fun s : ℝ => KM + s) 0 := continuousAt_const.add continuousAt_id
    have hne : (fun s : ℝ => KM + s) 0 ≠ 0 := by
      simp only [add_zero]
      exact hK0
    have hcont : ContinuousAt (fun s : ℝ => V / (KM + s)) 0 :=
      continuousAt_const.div hden hne
    have hlim : Tendsto (fun s : ℝ => V / (KM + s)) (nhdsWithin 0 (Ioi 0))
        (𝓝 (V / (KM + 0))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have heq : (fun s : ℝ => V / (KM + s)) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun s : ℝ => mmRate V KM s / s) :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        (fun s hs => (mmRate_div V KM s (ne_of_gt hs)).symm)
    simpa using hlim.congr' heq
  have hmm : Tendsto (fun s : ℝ => mmRate V KM s) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hnum : ContinuousAt (fun s : ℝ => V * s) 0 := continuousAt_const.mul continuousAt_id
    have hden : ContinuousAt (fun s : ℝ => KM + s) 0 := continuousAt_const.add continuousAt_id
    have hne : (fun s : ℝ => KM + s) 0 ≠ 0 := by
      simp only [add_zero]
      exact hK0
    have hcont : ContinuousAt (fun s : ℝ => V * s / (KM + s)) 0 := hnum.div hden hne
    have hlim : Tendsto (fun s : ℝ => V * s / (KM + s)) (nhdsWithin 0 (Ioi 0))
        (𝓝 (V * 0 / (KM + 0))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [mmRate] using hlim
  exact hdiv.prodMk_nhds hmm

/-- The plotted curve tends to `(0, V)` as `s → ∞`: `V / (KM + s) → 0`, and `v → V` by
`tendsto_mmRate`. -/
private lemma eadieHofstee_tendsto_atTop (V KM : ℝ) :
    Tendsto (fun s : ℝ => (mmRate V KM s / s, mmRate V KM s))
      atTop (𝓝 (0, V)) := by
  have h1 : Tendsto (fun s : ℝ ↦ KM + s) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have hdiv0 : Tendsto (fun s : ℝ => V / (KM + s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have hdiv : Tendsto (fun s : ℝ => mmRate V KM s / s) atTop (𝓝 0) := by
    have heq : (fun s : ℝ => V / (KM + s)) =ᶠ[atTop]
        (fun s : ℝ => mmRate V KM s / s) :=
      Filter.eventuallyEq_of_mem (eventually_ne_atTop 0)
        (fun s hs => (mmRate_div V KM s hs).symm)
    exact Filter.Tendsto.congr' heq hdiv0
  have hmm : Tendsto (fun s : ℝ => mmRate V KM s) atTop (𝓝 V) :=
    tendsto_mmRate V KM
  exact hdiv.prodMk_nhds hmm

/-- The supporting line `y = V - KM * x` has slope `-KM` everywhere. -/
private lemma eadieHofstee_line_hasDerivAt (V KM x : ℝ) :
    HasDerivAt (fun x : ℝ => V - KM * x) (-KM) x := by
  have h := ((hasDerivAt_id' x).const_mul KM).const_sub V
  simpa using h

/-- For `KM > 0`, the supporting line vanishes exactly at `x = V / KM`. -/
private lemma eadieHofstee_line_eq_zero_iff (V KM x : ℝ) (hK : 0 < KM) :
    V - KM * x = 0 ↔ x = V / KM := by
  have hK0 : KM ≠ 0 := ne_of_gt hK
  rw [eq_div_iff hK0]
  constructor
  · intro h
    have h' : KM * x = V := by linarith
    linarith
  · intro h
    linarith

/-- For positive `V` and `KM`, the Michaelis–Menten rate `v` satisfies the Eadie–Hofstee identity
`v(s) = V - KM * (v(s) / s)` for every `s > 0`. Its plot `(v(s) / s, v(s))`, for `s > 0`, is exactly
the open segment of `y = V - KM * x` with `0 < x < V / KM`. As substrate increases, the first
coordinate strictly decreases and the second strictly increases. The right-sided limit at zero is
`(V / KM, 0)`, and the limit at infinity is `(0, V)`. The supporting line has slope `-KM`, vertical
intercept `V`, and horizontal intercept `V / KM`; the intercepts are limiting endpoints excluded
from the plotted segment.

Source: J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten
kinetic constants from various linear transformations", Journal of Biological Chemistry
240(2) (1965), 863–869, Equation 1a,
https://www.jbc.org/article/S0021-9258(17)45254-9/pdf.
See also B. H. J. Hofstee, Science 116 (1952), 329, cited there for this plot. -/
public theorem mmRate_eadieHofstee (V KM : ℝ) (hV : 0 < V) (hK : 0 < KM) :
    (∀ s : ℝ, 0 < s → mmRate V KM s = V - KM * (mmRate V KM s / s)) ∧
      (∀ x y : ℝ,
        (∃ s : ℝ, 0 < s ∧ x = mmRate V KM s / s ∧ y = mmRate V KM s) ↔
          y = V - KM * x ∧ 0 < x ∧ x < V / KM) ∧
      StrictAntiOn (fun s : ℝ => mmRate V KM s / s) (Ioi 0) ∧
      StrictMonoOn (mmRate V KM) (Ioi 0) ∧
      Tendsto (fun s : ℝ => (mmRate V KM s / s, mmRate V KM s))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (V / KM, 0)) ∧
      Tendsto (fun s : ℝ => (mmRate V KM s / s, mmRate V KM s))
        atTop (𝓝 (0, V)) ∧
      (∀ x : ℝ, HasDerivAt (fun x : ℝ => V - KM * x) (-KM) x) ∧
      V - KM * 0 = V ∧
      (∀ x : ℝ, V - KM * x = 0 ↔ x = V / KM)
    := by
  refine ⟨fun s hs => eadieHofstee_identity V KM s hK hs,
    fun x y => eadieHofstee_mem_range V KM x y hV hK,
    mmRate_div_strictAntiOn V KM hV hK,
    mmRate_strictMono_Ioi V KM hV hK,
    eadieHofstee_tendsto_zero V KM hK,
    eadieHofstee_tendsto_atTop V KM,
    fun x => eadieHofstee_line_hasDerivAt V KM x,
    by simp,
    fun x => eadieHofstee_line_eq_zero_iff V KM x hK⟩

end Domains.Biology.EadieHofstee
