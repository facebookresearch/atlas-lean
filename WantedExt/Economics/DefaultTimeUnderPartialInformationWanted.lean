/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Adapted

/-! # Default time under partial information -/

namespace WantedExt.Economics.DefaultTimeUnderPartialInformation

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private abbrev ObservationTime (T : ℝ≥0) := ↥(Set.Iic T)

-- Keep an unbounded clock for the path definitions and a finite horizon for the filtrations.
private noncomputable def zeroBefore (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  sSup ((fun s : ℝ≥0 => (s : ℝ)) '' {s | s ≤ t ∧ x s = 0})

private noncomputable def leftZeroLimit (g : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  sSup (g '' Set.Iio t)

private noncomputable def timeInf (events : Set ℝ≥0) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' events)

private noncomputable def observedSign (y : ℝ) : ℝ := if 0 < y then 1 else -1

private def nullFiltration {Ω : Type*} [m : MeasurableSpace Ω] (T : ℝ≥0)
    (Q : Measure Ω) (F : Filtration (ObservationTime T) m) [F.IsComplete Q] :
    Filtration (ObservationTime T) m :=
  Filtration.const _ (MeasurableSpace.generateFrom {A | Q A = 0}) <| by
    apply MeasurableSpace.generateFrom_le
    intro A hA
    let t : ObservationTime T := ⟨0, Set.mem_Iic.mpr (zero_le : (0 : ℝ≥0) ≤ T)⟩
    exact F.le t A (Filtration.IsComplete.measurableSet_of_null (𝓕 := F) hA t)

private structure MarketModel (Ω : Type*) [m : MeasurableSpace Ω] (T : ℝ≥0) where
  lastZero : ℝ≥0 → Ω → ℝ
  distressTime : Ω → ℝ≥0∞
  defaultTime : Ω → ℝ≥0∞
  reflectedBalance : ℝ≥0 → Ω → ℝ
  reflectedLastZero : ℝ≥0 → Ω → ℝ
  measurableSign : ∀ t : ObservationTime T,
    StronglyMeasurable (fun ω => observedSign (reflectedBalance t.val ω))
  market : Filtration (ObservationTime T) m

/-- **Default time under partial information.** Let `P` be the physical probability measure
and `Q` a probability measure equivalent to `P` (absolute continuity in both directions).
Each supplied discounted traded price is a martingale under `Q` in management's filtration
`F` on `[0,T]`. These two market assumptions specify the role of `Q`; the path and filtration
formulas do not use `P` or the traded prices. Management's filtration is right-continuous
and contains the `Q`-null sets. The normalized balance `X` is a standard Brownian motion
started at zero `Q`-almost surely and is adapted to `F`. The Brownian path is indexed by all
nonnegative times, even though observations stop at `T`.

For a positive parameter `α`, let `g(t)` be the supremum of the zero times of `X` up to and
including `t`, and `g(t−)` its left limit (the supremum of `g(s)` over `s < t`). The distress
time `τ_α` is the infimum of positive times `t` with `t - g(t) ≥ α² / 2` and `X_s < 0` for
all `g(t−) < s < t`. The formulas make sense for any `α`; positivity records the domain
of the distress model. The default time is the infimum of the times strictly after `τ_α` with
`X_t = 2 X_(τ_α)`. An empty time set has infimum `+∞`. On a path with no distress, `Y` is
`X` at every finite time; otherwise `Y = X` before distress and `Y_t = 2 X_(τ_α) - X_t`
from distress onward. The last zero of `Y` is obtained by the same supremum rule.

The market observes `+1` if `Y_t > 0` and `-1` otherwise. Its filtration on `[0,T]` is the
right-continuous modification of the observation filtration after adjoining the `Q`-null
sets. It is the least complete right-continuous filtration making the observed sign adapted,
and is contained in management's filtration. Pathwise, the default time also equals the
infimum of the times strictly after distress at which `Y` is zero, with the same empty-set
convention.

Source: U. Çetin, R. Jarrow, P. Protter and Y. Yıldırım, *Modeling credit risk with partial
information*, Ann. Appl. Probab. 14 (2004), 1167–1178,
<https://doi.org/10.1214/105051604000000251>. In the IMS electronic reprint arXiv:math/0407060v1,
§2 (p. 3) specifies the equivalent martingale measure; §§2.1–2.2 (pp. 3–4) give the normalized
Brownian balance, last zero, distress and strict default barrier. Section 3 (p. 5) gives the
reflected balance, sign observation and completed right-continuous filtration. The source does
not prove the explicit sign measurability, the least-filtration and inclusion clauses, or the
strict reflected hitting-time identity with the all-path empty-infimum convention. -/
public def_wanted defaultTimeUnderPartialInformation {Ω ι : Type*} [m : MeasurableSpace Ω]
    (T : ℝ≥0) (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (_hEquivalent : Q ≪ P ∧ P ≪ Q)
    (F : Filtration (ObservationTime T) m) [F.IsComplete Q] [F.IsRightContinuous]
    (discountedPrice : ι → ObservationTime T → Ω → ℝ)
    (_hMartingale : ∀ i, Martingale (discountedPrice i) F Q)
    (X : ℝ≥0 → Ω → ℝ) (hBrownian : IsBrownianReal X Q)
    (hAdapt : Adapted F (fun t : ObservationTime T => X t.val)) (α : ℝ) (_hα : 0 < α) :
    { model : MarketModel Ω T //
      let sign : ObservationTime T → Ω → ℝ :=
        fun t ω => observedSign (model.reflectedBalance t.val ω)
      model.lastZero = (fun t ω => zeroBefore (fun s => X s ω) t) ∧
      model.distressTime = (fun ω => timeInf {t | 0 < t ∧
        α ^ 2 / 2 ≤ (t : ℝ) - model.lastZero t ω ∧
        ∀ s : ℝ≥0, leftZeroLimit (fun r => model.lastZero r ω) t < (s : ℝ) →
          s < t → X s ω < 0}) ∧
      model.defaultTime = (fun ω => timeInf {t | (model.distressTime ω) < (t : ℝ≥0∞) ∧
        X t ω = 2 * X (model.distressTime ω).toNNReal ω}) ∧
      model.reflectedBalance = (fun (t : ℝ≥0) ω =>
        if (t : ℝ≥0∞) < model.distressTime ω then X t ω
        else 2 * X (model.distressTime ω).toNNReal ω - X t ω) ∧
      model.reflectedLastZero = (fun t ω => zeroBefore (fun s => model.reflectedBalance s ω) t) ∧
      model.market =
        ((Filtration.natural sign model.measurableSign) ⊔ nullFiltration T Q F).rightCont ∧
      IsLeast {G : Filtration (ObservationTime T) m |
        G.IsComplete Q ∧ G.IsRightContinuous ∧ Adapted G sign} model.market ∧
      model.market ≤ F ∧
      ∀ ω, model.defaultTime ω = timeInf {t | (model.distressTime ω) < (t : ℝ≥0∞) ∧
        model.reflectedBalance t ω = 0} }

end WantedExt.Economics.DefaultTimeUnderPartialInformation
