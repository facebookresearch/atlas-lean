/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OrliczSpace
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Probability.Process.Predictable

/-!
# Utility and loss bounds in the Orlicz setting

The loss Young function is determined by utility at nonpositive arguments. Its
Orlicz space controls losses, not the positive part of terminal gains. Portfolio
integrals are supplied as relations, not constructed here.

## References

* [Biagini and Frittelli, *A unified framework for utility maximization problems: an Orlicz
  space approach* (electronic reprint §§1–3)][biagini2008orlicz].
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace OrliczUtility

/-- A monotone utility taking real values or `−∞` has interior effective domain `(a,∞)`
with `a < 0`, is concave there, and tends to `−∞` at the left end of the real line.
The value at a finite `a` is not prescribed.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2, electronic reprint p. 8)][biagini2008orlicz]. -/
structure Utility where
  /-- The left endpoint, possibly `−∞`. -/
  a : EReal
  /-- The normalization puts zero strictly inside the domain. -/
  a_lt_zero : a < 0
  /-- The extended utility. -/
  u : ℝ → EReal
  /-- Utility is increasing on the real line. -/
  monotone_u : Monotone u
  /-- A utility value is never `+∞`. -/
  ne_top : ∀ x, u x ≠ ⊤
  /-- Utility is real throughout the interior of its domain. -/
  interior_finite : ∀ x : ℝ, a < (x : EReal) → ⊥ < u x
  /-- Utility is `−∞` to the left of a finite endpoint. -/
  below_domain : ∀ x : ℝ, (x : EReal) < a → u x = ⊥
  /-- Concavity of the real utility on the interior. -/
  concave : ConcaveOn ℝ {x : ℝ | a < (x : EReal)} (fun x => (u x).toReal)
  /-- Utility tends to `−∞` along arbitrarily large losses. -/
  tendsto_bot : Tendsto u atBot (𝓝 ⊥)

/-- The nonnegative loss integrand `−u(−|x|) + u(0)`. The conversion to `ℝ≥0∞` keeps an
infinite loss infinite; monotonicity gives nonnegativity and `u(0)` is finite.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.1.1, electronic reprint p. 10)][biagini2008orlicz]. -/
noncomputable def lossYoung (U : Utility) (x : ℝ) : ℝ≥0∞ :=
  (((U.u 0).toReal : EReal) - U.u (-|x|)).toENNReal

/-- The convex conjugate of utility at a nonnegative price `y`.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§1, conjugate Φ, electronic reprint p. 2)][biagini2008orlicz]. -/
noncomputable def utilityConjugate (U : Utility) (y : ℝ≥0) : EReal :=
  ⨆ x : ℝ, U.u x - ((x * (y : ℝ) : ℝ) : EReal)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The extended expectation of a signed extended-real variable. Subtract the integral of the
negative part from that of the positive part; if the negative part has infinite integral,
use `−∞`, including when both parts are infinite. This explicitly adopts the convention
that undefined signed expectations count as `−∞` in the utility maximization.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§1, Eq. (1), electronic reprint pp. 1–2)][biagini2008orlicz].
The convention for the double-infinite case is explicit here. -/
noncomputable def extendedExpectation (P : Measure Ω) (f : Ω → EReal) : EReal :=
  let n := ∫⁻ ω, (-f ω).toENNReal ∂P
  if n = ∞ then ⊥ else ((∫⁻ ω, (f ω).toENNReal ∂P) : EReal) - (n : EReal)

/-- Assumption (A1): strict concavity and continuous differentiability on `(a,∞)`, with
Inada limits `u′(a+) = ∞` and `u′(∞) = 0`. When `a = −∞`, the first is the limit at `atBot`.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§1, Assumption (A1), electronic reprint p. 2)][biagini2008orlicz]. -/
def SatisfiesInada (U : Utility) : Prop :=
  let domain := {x : ℝ | U.a < (x : EReal)}
  let f := fun x => (U.u x).toReal
  StrictConcaveOn ℝ domain f ∧ ContDiffOn ℝ 1 f domain ∧
  Tendsto (fun x => ((deriv f x : ℝ) : EReal))
    (if U.a = ⊥ then atBot else 𝓝[Set.Ioi U.a.toReal] U.a.toReal) (𝓝 ⊤) ∧
  Tendsto (deriv f) atTop (𝓝 0)

variable (P : Measure Ω)

/-- Assumption (A2): the absolutely continuous finite measures whose density has finite
conjugate expectation do not change when that density is scaled by a positive factor.
The universal form is equivalent to requiring the same integrability class at each scale.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§1, Eq. (3), and §4, Remark 24, pp. 2 and 22)][biagini2008orlicz]. -/
def ConjugateScaleInvariant (U : Utility) : Prop :=
  ∀ (Q : Measure Ω) [IsFiniteMeasure Q], Q ≪ P →
    ∀ c : ℝ≥0, 0 < c →
      (extendedExpectation P (fun ω => utilityConjugate U (Q.rnDeriv P ω).toNNReal) < ⊤ ↔
       extendedExpectation P (fun ω => utilityConjugate U (c * (Q.rnDeriv P ω).toNNReal)) < ⊤)

/-- A nonnegative loss bound is compatible if every strictly positive scaling of the loss
has expected utility greater than `−∞`.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§1, Definition 3, Eq. (6), reprint p. 4)][biagini2008orlicz]. -/
def IsCompatibleLoss (U : Utility) (W : Ω →ₘ[P] ℝ) : Prop :=
  0 ≤ W ∧ ∀ c : ℝ, 0 < c → extendedExpectation P (fun ω => U.u (-c * W ω)) > ⊥

/-- A nonnegative loss bound is weakly compatible when the same condition holds at some
positive scale. The minus sign corrects the displayed positive sign in Eq. (8): Remark 6
uses the negative utility argument in the equivalent Orlicz membership condition.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (Definition 5, Eq. (8), p. 6 and Remark 6, p. 10)][biagini2008orlicz]. -/
def IsWeaklyCompatibleLoss (U : Utility) (W : Ω →ₘ[P] ℝ) : Prop :=
  0 ≤ W ∧ ∃ c : ℝ, 0 < c ∧ extendedExpectation P (fun ω => U.u (-c * W ω)) > ⊥

private lemma extendedExpectation_gt_bot_iff (P : Measure Ω) (f : Ω → EReal) :
    ⊥ < extendedExpectation P f ↔ (∫⁻ ω, (-f ω).toENNReal ∂P) < ∞ := by
  unfold extendedExpectation
  dsimp only
  split_ifs with hn
  · simp [hn]
  · rw [bot_lt_iff_ne_bot, sub_eq_add_neg, EReal.add_ne_bot_iff]
    simp [hn, lt_top_iff_ne_top]

/-- For a nonnegative loss bound, weak compatibility is exactly membership in the loss
Orlicz space. Adding the finite constant `u(0)` does not affect the finiteness of the
nonnegative loss integral.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (Def. 5, Eq. (8), p. 6; Remark 6, p. 10)][biagini2008orlicz]. -/
lemma weaklyCompatibleLoss_iff_hasFiniteModular [IsFiniteMeasure P] (U : Utility)
    (W : Ω →ₘ[P] ℝ) (hW : 0 ≤ W) :
    IsWeaklyCompatibleLoss P U W ↔ Orlicz.HasFiniteModular P (lossYoung U) W := by
  have hW' : ∀ᵐ ω ∂P, 0 ≤ W ω := by
    filter_upwards [AEEqFun.coeFn_le.mpr hW, AEEqFun.coeFn_zero (μ := P) (β := ℝ)] with ω hw hz
    simpa only [hz, Pi.zero_apply] using hw
  rw [IsWeaklyCompatibleLoss, and_iff_right hW]
  refine exists_congr fun c => and_congr_right fun hc => ?_
  change (⊥ < extendedExpectation P (fun ω => U.u (-c * W ω))) ↔ _
  rw [extendedExpectation_gt_bot_iff]
  let r := (U.u 0).toReal
  let L : Ω → EReal := fun ω => -U.u (-c * W ω)
  have heq : (fun ω => lossYoung U (c * W ω)) =ᵐ[P]
      (fun ω => ((r : EReal) + L ω).toENNReal) := by
    filter_upwards [hW'] with ω hω
    simp only [lossYoung, abs_of_nonneg (mul_nonneg hc.le hω), neg_mul, sub_eq_add_neg, L, r]
  change (∫⁻ ω, (L ω).toENNReal ∂P) < ∞ ↔ Orlicz.modular P (lossYoung U) c W < ∞
  unfold Orlicz.modular
  rw [lintegral_congr_ae heq]
  constructor
  · intro h
    refine lt_of_le_of_lt (lintegral_mono fun _ => EReal.toENNReal_add_le) ?_
    rw [lintegral_add_left measurable_const, lintegral_const]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _), h⟩
  · intro h
    have hcanc (ω : Ω) : (-(r : EReal)) + ((r : EReal) + L ω) = L ω := by
      rw [add_comm, ← sub_eq_add_neg, add_comm (r : EReal), EReal.add_sub_cancel_right]
    calc
      (∫⁻ ω, (L ω).toENNReal ∂P) ≤
          ∫⁻ ω, (-(r : EReal)).toENNReal + ((r : EReal) + L ω).toENNReal ∂P := by
        apply lintegral_mono
        intro ω
        exact (congrArg EReal.toENNReal (hcanc ω)).symm.le.trans EReal.toENNReal_add_le
      _ < ∞ := by
        rw [lintegral_add_left measurable_const, lintegral_const]
        exact ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top (by rw [← EReal.coe_neg]; simp) (measure_lt_top _ _), h⟩

variable {P} (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (T : ℝ≥0) {d : ℕ}

/-- The `W`-admissible strategies lie in the domain of the supplied stochastic integral:
`gain H G` represents `G = H · S` for the price process `S`. Their gains stay above
`−cW` on one full-measure event throughout `[0,T]` for some `c > 0`. The relation is a
parameter, intended as the integration graph for the source's semimartingale under the
usual filtration conditions; no construction of this integration graph is asserted here.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§1, Eq. (4), electronic reprint p. 4)][biagini2008orlicz]. -/
def IsLossBoundedStrategy
    (gain : (ℝ≥0 → Ω → Fin d → ℝ) → (ℝ≥0 → Ω → ℝ) → Prop)
    (W : Ω →ₘ[P] ℝ) (H : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  IsStronglyPredictable F H ∧ 0 ≤ W ∧ ∃ G, gain H G ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, -c * W ω ≤ G t ω

/-- Terminal gains `Kᵂ` of predictable strategies whose gains are bounded below by `−cW`
throughout the horizon. `gain` describes admissible integrands and their stochastic integrals;
the terminal values are identified up to `P`-almost everywhere equality.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (Eq. (4) and Definition 12, reprint pp. 4 and 15)][biagini2008orlicz]. -/
def lossBoundedTerminalGains
    (gain : (ℝ≥0 → Ω → Fin d → ℝ) → (ℝ≥0 → Ω → ℝ) → Prop)
    (W : Ω →ₘ[P] ℝ) : Set (Ω →ₘ[P] ℝ) :=
  {k | ∃ H G, IsStronglyPredictable F H ∧ 0 ≤ W ∧ gain H G ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, -c * W ω ≤ G t ω) ∧ G T =ᵐ[P] k}

/-- The loss bound is suitable if it is at least one and, for each asset, a scalar predictable
integrand is nowhere zero on one full-measure event, with absolute gains bounded by `W`
throughout the horizon. `coordGain i` is the graph of integration against the `i`th asset.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§1, Definition 2, Eq. (5), reprint p. 4)][biagini2008orlicz]. -/
def IsSuitableLoss
    (coordGain : Fin d → (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → Prop)
    (W : Ω →ₘ[P] ℝ) : Prop :=
  1 ≤ W ∧ ∀ i, ∃ H G, IsStronglyPredictable F H ∧ coordGain i H G ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, H t ω ≠ 0) ∧ ∀ᵐ ω ∂P, ∀ t ≤ T, |G t ω| ≤ W ω

/-- The primal `W`-loss-bounded value at initial capital `x`, maximizing extended expected
utility over terminal gains of `W`-admissible strategies.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§3, Definition 12, Eq. (13), reprint p. 15)][biagini2008orlicz]. -/
noncomputable def lossBoundedPrimalValue (U : Utility)
    (gain : (ℝ≥0 → Ω → Fin d → ℝ) → (ℝ≥0 → Ω → ℝ) → Prop)
    (W : Ω →ₘ[P] ℝ) (x : ℝ) : EReal :=
  ⨆ k : lossBoundedTerminalGains F T gain W, extendedExpectation P (fun ω => U.u (x + k.val ω))

end OrliczUtility
