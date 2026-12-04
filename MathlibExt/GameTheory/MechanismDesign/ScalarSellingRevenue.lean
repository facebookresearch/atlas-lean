/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import MathlibExt.GameTheory.MechanismDesign.RegularSellingMechanism
import MathlibExt.GameTheory.MechanismDesign.SingleParameter
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Scalar selling revenue for arbitrary distributions

The optimum over all measurable truthful and individually rational mechanisms is the supremum
of posted-price revenues. A grid approximates the payment bound by a mixture of posted prices
with total weight at most one and an additive error bounded by the mesh size. The error is
uniform in the type, so the argument does not need integrability of values.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathlibExt.GameTheory.MechanismDesign

/-- Feasible expected allocation of one item, expressed as a probability in `[0, 1]`. -/
abbrev AllocationProbability := Set.Icc (0 : ℝ) 1

/-- Value of receiving one item with the given probability. -/
def scalarValue (x : ℝ≥0) (a : AllocationProbability) : ℝ := (x : ℝ) * (a : ℝ)

/-- A posted price, with weak acceptance (the buyer buys at equality). -/
noncomputable def postedPrice (t : ℝ≥0) : RegularSellingMechanism scalarValue where
  alloc x := if t ≤ x then ⟨1, by simp⟩ else ⟨0, by simp⟩
  payment x := if t ≤ x then (t : ℝ) else 0
  measurable_alloc := measurable_const.piecewise measurableSet_Ici measurable_const
  measurable_payment := measurable_const.piecewise measurableSet_Ici measurable_const
  dsic x r := by
    by_cases hx : t ≤ x <;> by_cases hr : t ≤ r <;>
      simp only [scalarValue, hx, hr, ite_true, ite_false, mul_one, mul_zero, sub_zero, le_refl,
        sub_nonneg, NNReal.coe_le_coe, sub_nonpos]
    exact (lt_of_not_ge hx).le
  ir x := by
    by_cases hx : t ≤ x <;> simp [scalarValue, hx]

/-- Revenue of a scalar price at any law, including atoms at the price. -/
noncomputable def postedRevenue (μ : Measure ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ :=
  (t : ℝ≥0∞) * μ (Ici t)

/-- Monopoly revenue is a supremum; a best finite price need not exist. -/
noncomputable def monopolyRevenue (μ : Measure ℝ≥0) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, postedRevenue μ t

/-- The one-item price mechanism earns its price times the weak tail probability. -/
theorem postedPrice_positiveRevenue (μ : Measure ℝ≥0) (t : ℝ≥0) :
    (postedPrice t).positiveRevenue μ = postedRevenue μ t := by
  have h : (fun x => ENNReal.ofReal ((postedPrice t).payment x)) =
      (Ici t).indicator (fun _ => (t : ℝ≥0∞)) := by
    funext x
    by_cases hx : t ≤ x <;> simp [postedPrice, Set.indicator, hx]
  rw [RegularSellingMechanism.positiveRevenue, h, lintegral_indicator_const measurableSet_Ici]
  rfl

private theorem scalar_alloc_monotone (M : RegularSellingMechanism scalarValue) :
    Monotone (fun x => (M.alloc x : ℝ)) := by
  intro x y hxy
  let Q : ℝ → ℝ := fun t => (M.alloc t.toNNReal : ℝ)
  let P : ℝ → ℝ := fun t => M.payment t.toNNReal
  have hIC : SingleParameter.IsIncentiveCompatibleOn Q P 0 (y : ℝ) := by
    intro s hs t ht
    have h := M.dsic t.toNNReal s.toNNReal
    simpa [scalarValue, Q, P, SingleParameter.truthfulUtility, Real.coe_toNNReal t ht.1] using h
  have h := hIC.allocation_monotoneOn ⟨x.coe_nonneg, hxy⟩ ⟨y.coe_nonneg, le_rfl⟩ hxy
  simpa [Q] using h

private theorem scalar_payment_mono (M : RegularSellingMechanism scalarValue) :
    Monotone M.payment := by
  intro x y hxy
  have hq := scalar_alloc_monotone M hxy
  have h := M.dsic x y
  change (x : ℝ) * (M.alloc y : ℝ) - M.payment y ≤
    (x : ℝ) * (M.alloc x : ℝ) - M.payment x at h
  linarith [mul_le_mul_of_nonneg_left hq x.coe_nonneg]

private noncomputable def gridPrice (ε : ℝ≥0) (k : ℕ) : ℝ≥0 := (k : ℝ≥0) * ε

private noncomputable def gridIncrement (M : RegularSellingMechanism scalarValue)
    (ε : ℝ≥0) (k : ℕ) : ℝ :=
  (M.alloc (gridPrice ε (k + 1)) : ℝ) - (M.alloc (gridPrice ε k) : ℝ)

private theorem gridIncrement_nonneg (M : RegularSellingMechanism scalarValue)
    (ε : ℝ≥0) (k : ℕ) : 0 ≤ gridIncrement M ε k := by
  apply sub_nonneg.mpr (scalar_alloc_monotone M ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) zero_le

private theorem gridIncrement_sum (M : RegularSellingMechanism scalarValue)
    (ε : ℝ≥0) (n : ℕ) :
    ∑ k ∈ Finset.range n, gridIncrement M ε k =
      (M.alloc (gridPrice ε n) : ℝ) - (M.alloc 0 : ℝ) := by
  unfold gridIncrement
  rw [Finset.sum_range_sub (fun k => (M.alloc (gridPrice ε k) : ℝ)) n]
  simp [gridPrice]

private theorem gridPayment_bound (M : RegularSellingMechanism scalarValue)
    (ε : ℝ≥0) (n : ℕ) :
    M.payment (gridPrice ε n) ≤
      ∑ k ∈ Finset.range n, (gridPrice ε (k + 1) : ℝ) * gridIncrement M ε k := by
  induction n with
  | zero =>
    simpa [gridPrice, scalarValue] using M.ir 0
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := M.dsic (gridPrice ε (n + 1)) (gridPrice ε n)
    simp only [scalarValue] at h
    unfold gridIncrement at ih ⊢
    linarith

private theorem gridPayment_le_mesh_add (M : RegularSellingMechanism scalarValue)
    (ε : ℝ≥0) (n : ℕ) :
    M.payment (gridPrice ε n) ≤ (ε : ℝ) +
      ∑ k ∈ Finset.range n, (gridPrice ε k : ℝ) * gridIncrement M ε k := by
  have hshift (k : ℕ) : (gridPrice ε (k + 1) : ℝ) = (gridPrice ε k : ℝ) + (ε : ℝ) := by
    simp [gridPrice, add_mul]
  have hq : ∑ k ∈ Finset.range n, gridIncrement M ε k ≤ 1 := by
    rw [gridIncrement_sum]
    linarith [(M.alloc (gridPrice ε n)).2.2, (M.alloc 0).2.1]
  have hc := mul_le_mul_of_nonneg_left hq ε.coe_nonneg
  have hp := gridPayment_bound M ε n
  simp only [hshift, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hp
  linarith

private noncomputable def gridCharge (M : RegularSellingMechanism scalarValue)
    (ε : ℝ≥0) (k : ℕ) (x : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (gridIncrement M ε k) *
    (Ici (gridPrice ε k)).indicator (fun _ => (gridPrice ε k : ℝ≥0∞)) x

private theorem payment_le_grid (M : RegularSellingMechanism scalarValue)
    (ε : ℝ≥0) (hε : 0 < ε) (x : ℝ≥0) :
    ENNReal.ofReal (M.payment x) ≤ (ε : ℝ≥0∞) + ∑' k, gridCharge M ε k x := by
  let n := ⌈(x : ℝ) / (ε : ℝ)⌉₊
  have hε' : (0 : ℝ) < ε := hε
  have hxn : x ≤ gridPrice ε n := by
    change (x : ℝ) ≤ (gridPrice ε n : ℝ)
    simpa [gridPrice, n] using (div_le_iff₀ hε').mp (Nat.le_ceil ((x : ℝ) / (ε : ℝ)))
  have hkx (k : ℕ) (hk : k ∈ Finset.range n) : gridPrice ε k ≤ x := by
    change (gridPrice ε k : ℝ) ≤ (x : ℝ)
    have h := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
    simpa [gridPrice] using ((lt_div_iff₀ hε').mp h).le
  have hn (k : ℕ) : 0 ≤ (gridPrice ε k : ℝ) * gridIncrement M ε k :=
    mul_nonneg (gridPrice ε k).coe_nonneg (gridIncrement_nonneg M ε k)
  calc
    ENNReal.ofReal (M.payment x) ≤ ENNReal.ofReal ((ε : ℝ) +
        ∑ k ∈ Finset.range n, (gridPrice ε k : ℝ) * gridIncrement M ε k) :=
      ENNReal.ofReal_le_ofReal ((scalar_payment_mono M hxn).trans (gridPayment_le_mesh_add M ε n))
    _ = (ε : ℝ≥0∞) + ∑ k ∈ Finset.range n, gridCharge M ε k x := by
      rw [ENNReal.ofReal_add ε.coe_nonneg (Finset.sum_nonneg fun k _ => hn k),
        ENNReal.ofReal_sum_of_nonneg fun k _ => hn k, ENNReal.ofReal_coe_nnreal]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ENNReal.ofReal_mul (gridPrice ε k).coe_nonneg, mul_comm]
      simp [gridCharge, hkx k hk]
    _ ≤ (ε : ℝ≥0∞) + ∑' k, gridCharge M ε k x := by
      rw [ENNReal.tsum_eq_iSup_nat]
      exact add_le_add le_rfl (le_iSup (fun i => ∑ k ∈ Finset.range i, gridCharge M ε k x) n)

private theorem measurable_gridCharge (M : RegularSellingMechanism scalarValue)
    (ε : ℝ≥0) (k : ℕ) : Measurable (gridCharge M ε k) :=
  measurable_const.mul (measurable_const.indicator measurableSet_Ici)

private theorem gridCharge_sum_integral_le (M : RegularSellingMechanism scalarValue)
    (μ : Measure ℝ≥0) (ε : ℝ≥0) :
    (∑' k, ∫⁻ x, gridCharge M ε k x ∂μ) ≤ monopolyRevenue μ := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have hw : ∑ k ∈ Finset.range n, ENNReal.ofReal (gridIncrement M ε k) ≤ 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => gridIncrement_nonneg M ε k), gridIncrement_sum,
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      linarith [(M.alloc (gridPrice ε n)).2.2, (M.alloc 0).2.1])
  calc
    _ ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (gridIncrement M ε k) * monopolyRevenue μ := by
      refine Finset.sum_le_sum fun k _ => ?_
      unfold gridCharge
      rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Ici),
        lintegral_indicator_const measurableSet_Ici]
      gcongr
      exact le_iSup (postedRevenue μ) (gridPrice ε k)
    _ ≤ 1 * monopolyRevenue μ := by
      rw [← Finset.sum_mul]
      gcongr
    _ = _ := one_mul _

/-- Every regular scalar mechanism is bounded by the monopoly posted-price revenue.
The proof does not require a finite mean or a finite menu. -/
theorem scalar_positiveRevenue_le_monopolyRevenue (M : RegularSellingMechanism scalarValue)
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] : M.positiveRevenue μ ≤ monopolyRevenue μ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  calc
    _ ≤ ∫⁻ x, (ε : ℝ≥0∞) + ∑' k, gridCharge M ε k x ∂μ :=
      lintegral_mono (payment_le_grid M ε hε)
    _ = (ε : ℝ≥0∞) + ∑' k, ∫⁻ x, gridCharge M ε k x ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum (fun k => (measurable_gridCharge M ε k).aemeasurable)]
    _ ≤ monopolyRevenue μ + (ε : ℝ≥0∞) := by
      rw [add_comm (monopolyRevenue μ)]
      exact add_le_add le_rfl (gridCharge_sum_integral_le M μ ε)

/-- The actual scalar optimum equals monopoly revenue. Price optimization is a consequence,
not a restriction on admissible mechanisms. -/
theorem scalar_optimalRevenue_eq_monopolyRevenue (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] :
    RegularSellingMechanism.optimalRevenue scalarValue μ = monopolyRevenue μ := by
  apply le_antisymm
  · exact iSup_le fun M => scalar_positiveRevenue_le_monopolyRevenue M μ
  · refine iSup_le fun t => ?_
    rw [← postedPrice_positiveRevenue]
    exact le_iSup (fun M : RegularSellingMechanism scalarValue => M.positiveRevenue μ)
      (postedPrice t)

/-- In signed extended reals, the supremum of actual scalar expected payments is the
monopoly posted-price benchmark. -/
theorem iSup_scalar_expectedRevenue_eq_monopolyRevenue (μ : Measure ℝ≥0)
    [IsProbabilityMeasure μ] :
    (⨆ M : RegularSellingMechanism scalarValue, M.expectedRevenue μ) =
      (monopolyRevenue μ : EReal) := by
  rw [← RegularSellingMechanism.coe_optimalRevenue (value := scalarValue) μ 0
    (by simp [scalarValue]) (fun x a => mul_nonneg x.coe_nonneg a.2.1)
    (⟨0, by simp⟩ : AllocationProbability), scalar_optimalRevenue_eq_monopolyRevenue]

end MathlibExt.GameTheory.MechanismDesign
