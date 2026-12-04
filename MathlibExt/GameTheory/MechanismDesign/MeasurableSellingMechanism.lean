/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
import Mathlib.Tactic.Linarith

/-!
# Revenue of a measurable one-buyer mechanism

A direct mechanism specifies a feasible expected allocation and an expected transfer at each
report. The outcome type supplies the feasible allocations. Utility is value minus payment.
There is no cardinality constraint on the range of the outcome rule.

The model of IC and IR mechanisms for one buyer is that of Hart and Nisan, *Approximate Revenue
Maximization with Multiple Items*, [arXiv:1204.1846v2](https://arxiv.org/abs/1204.1846v2),
§2.1 (pp. 7–8), with transfers that may be negative. Subtracting the payment of the zero type
is their footnote 15 (p. 9). The requirement that both rules be measurable, the signed revenue
as an `EReal` difference of two Lebesgue integrals, and the comparison of its supremum with the
supremum of positive parts are this file's own.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MathlibExt.GameTheory.MechanismDesign

/-- A feasible, measurable, truthful and individually rational direct selling mechanism for
one buyer. `value` values the feasible expected allocation, before subtracting payment.

The allocation and payment rules are measurable for the given measurable spaces, so that the
payment can be integrated. A supremum over these mechanisms is a supremum over measurable IC
and IR rules; this file does not prove that dropping measurability leaves it unchanged. -/
structure MeasurableSellingMechanism {V A : Type*} [MeasurableSpace V] [MeasurableSpace A]
    (value : V → A → ℝ) where
  /-- Expected allocation as a function of the report. -/
  alloc : V → A
  /-- Expected transfer to the seller, allowing subsidies. -/
  payment : V → ℝ
  /-- The allocation rule is measurable. -/
  measurable_alloc : Measurable alloc
  /-- The payment rule is measurable. -/
  measurable_payment : Measurable payment
  /-- Truthful reporting maximizes utility. -/
  dsic : ∀ x r, value x (alloc r) - payment r ≤ value x (alloc x) - payment x
  /-- Truthful utility is at least the utility of the outside option. -/
  ir : ∀ x, 0 ≤ value x (alloc x) - payment x

namespace MeasurableSellingMechanism

variable {V A : Type*} [MeasurableSpace V] [MeasurableSpace A] {value : V → A → ℝ}

/-- The one-buyer direct rule is DSIC in the general revelation-principle model. -/
theorem isDominantStrategyIncentiveCompatible (M : MeasurableSellingMechanism value) :
    IsDominantStrategyIncentiveCompatible (Θ := fun _ : Unit => V)
      (fun _ x (o : A × ℝ) => value x o.1 - o.2)
      (fun b => (M.alloc (b ()), M.payment (b ()))) := by
  intro i b r
  cases i
  simpa only [Function.update_self] using M.dsic (b ()) r

/-- Subtract the payment at a type `z` from every payment. The allocation is unchanged. When
values are nonnegative, the result is again a mechanism: a constant shift preserves incentive
compatibility, and every type may report `z`, which now costs nothing. -/
def normalize (M : MeasurableSellingMechanism value) (z : V)
    (hvalue : ∀ x a, 0 ≤ value x a) : MeasurableSellingMechanism value where
  alloc := M.alloc
  payment x := M.payment x - M.payment z
  measurable_alloc := M.measurable_alloc
  measurable_payment := M.measurable_payment.sub measurable_const
  dsic x r := by linarith [M.dsic x r]
  ir x := by linarith [M.dsic x z, hvalue x (M.alloc z)]

/-- A type that values every allocation at zero pays the least: its payment is at most the
payment at every report. -/
theorem payment_le_of_zeroValue (M : MeasurableSellingMechanism value) (z : V)
    (hz : ∀ a, value z a = 0) (x : V) : M.payment z ≤ M.payment x := by
  simpa only [hz, zero_sub, neg_le_neg_iff] using M.dsic z x

/-- Extended integral of the positive part of the expected transfer. -/
noncomputable def positiveRevenue (M : MeasurableSellingMechanism value) (μ : Measure V) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (M.payment x) ∂μ

/-- Extended integral of the negative part of the expected transfer: the expected subsidy. -/
noncomputable def negativeRevenue (M : MeasurableSellingMechanism value) (μ : Measure V) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (-M.payment x) ∂μ

/-- The expected signed payment, `positiveRevenue - negativeRevenue` in `EReal`. It is the
expectation of the payment, finite or infinite, whenever one of the two integrals is finite.
When both are infinite, `⊤ - ⊤` is `⊥` in `EReal`, a convention rather than an expectation. -/
noncomputable def expectedRevenue (M : MeasurableSellingMechanism value) (μ : Measure V) : EReal :=
  (M.positiveRevenue μ : EReal) - (M.negativeRevenue μ : EReal)

/-- The supremum of positive-part revenues over all mechanisms for `value`. -/
noncomputable def optimalRevenue (value : V → A → ℝ) (μ : Measure V) : ℝ≥0∞ :=
  ⨆ M : MeasurableSellingMechanism value, M.positiveRevenue μ

/-- Under a finite measure, if some type `z` values every allocation at zero, the expected
subsidy is finite. -/
theorem negativeRevenue_ne_top (M : MeasurableSellingMechanism value) (μ : Measure V)
    [IsFiniteMeasure μ] (z : V) (hz : ∀ a, value z a = 0) :
    M.negativeRevenue μ ≠ ∞ := by
  -- The payment at `z` is a uniform lower bound on payments.
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (-M.payment z) * μ Set.univ) ?_ ?_
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · rw [← lintegral_const]
    exact lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal (neg_le_neg (M.payment_le_of_zeroValue z hz x))

/-- For a mechanism that never pays the buyer, the signed revenue is the positive-part
revenue. -/
theorem expectedRevenue_eq_of_payment_nonneg (M : MeasurableSellingMechanism value) (μ : Measure V)
    (h : ∀ x, 0 ≤ M.payment x) : M.expectedRevenue μ = (M.positiveRevenue μ : EReal) := by
  have hn (x : V) : ENNReal.ofReal (-M.payment x) = 0 :=
    ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (h x))
  simp [expectedRevenue, negativeRevenue, hn]

/-- The signed revenue is at most the positive-part revenue. -/
theorem expectedRevenue_le_positiveRevenue (M : MeasurableSellingMechanism value) (μ : Measure V) :
    M.expectedRevenue μ ≤ (M.positiveRevenue μ : EReal) := by
  simpa only [expectedRevenue, sub_zero] using EReal.sub_le_sub
    (le_refl (M.positiveRevenue μ : EReal))
    (EReal.coe_ennreal_nonneg (M.negativeRevenue μ))

/-- With nonnegative values, a feasible allocation `a₀` and a type `z` that values every
allocation at zero, the supremum of positive-part revenues equals the supremum of signed
expected revenues. This is an identity between suprema, not between the two revenues of each
mechanism. -/
theorem coe_optimalRevenue (μ : Measure V) (z : V) (hz : ∀ a, value z a = 0)
    (hvalue : ∀ x a, 0 ≤ value x a) (a₀ : A) :
    (optimalRevenue value μ : EReal) =
      ⨆ M : MeasurableSellingMechanism value, M.expectedRevenue μ := by
  have hnorm (M : MeasurableSellingMechanism value) :
      ∀ x, 0 ≤ (M.normalize z hvalue).payment x :=
    fun x => sub_nonneg.mpr (M.payment_le_of_zeroValue z hz x)
  apply le_antisymm
  · let S := ⨆ M : MeasurableSellingMechanism value, M.expectedRevenue μ
    have hS : 0 ≤ S := by
      let Z : MeasurableSellingMechanism value :=
        ⟨fun _ => a₀, fun _ => 0, measurable_const, measurable_const, fun _ _ => le_rfl,
          fun x => by simpa only [sub_zero] using hvalue x a₀⟩
      exact le_trans (by simp [expectedRevenue, positiveRevenue, negativeRevenue, Z]) (le_iSup _ Z)
    change (optimalRevenue value μ : EReal) ≤ S
    rw [← EReal.coe_toENNReal hS, EReal.coe_ennreal_le_coe_ennreal_iff]
    unfold optimalRevenue
    refine iSup_le fun M => ?_
    -- Normalizing at `z` can only increase the positive-part revenue, and the normalized
    -- mechanism never pays the buyer, so its two revenues agree.
    have hle : M.positiveRevenue μ ≤ (M.normalize z hvalue).positiveRevenue μ :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
        change M.payment x ≤ M.payment x - M.payment z
        have hz' := M.ir z
        rw [hz] at hz'
        linarith)
    have h := EReal.toENNReal_le_toENNReal
      (le_iSup (fun N : MeasurableSellingMechanism value => N.expectedRevenue μ)
        (M.normalize z hvalue))
    rw [expectedRevenue_eq_of_payment_nonneg _ _ (hnorm M), EReal.toENNReal_coe] at h
    exact hle.trans h
  · refine iSup_le fun M => ?_
    have hle : (M.positiveRevenue μ : EReal) ≤ (optimalRevenue value μ : EReal) := by
      rw [EReal.coe_ennreal_le_coe_ennreal_iff]
      exact le_iSup (fun N : MeasurableSellingMechanism value => N.positiveRevenue μ) M
    simpa only [expectedRevenue, sub_zero] using EReal.sub_le_sub hle
      (EReal.coe_ennreal_nonneg (M.negativeRevenue μ))

end MeasurableSellingMechanism
end MathlibExt.GameTheory.MechanismDesign
