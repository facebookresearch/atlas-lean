/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weighted metric on one-sided binary itineraries

The weight at index `j` is `2⁻¹ ^ j`, including weight one at index zero. On binary
coordinates, the contribution of Mathlib's truncated coordinate distance equals the
weighted absolute digit difference. This identifies the series with the countable-product
metric, not with the distance given by the first differing digit alone.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
  (§11.4, (11.24)–(11.25), p. 300; §11.5, Lemma 11.6, p. 302)][teschlODEpreliminary]
-/

@[expose] public section

namespace SymbolicDynamics.BinaryDigitMetric

open scoped BigOperators

/-- A one-sided binary itinerary is a sequence indexed by the natural numbers including zero,
with digits in `Fin 2`.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, definition of Σ₂ preceding (11.23), p. 300)][teschlODEpreliminary]. -/
abbrev Itinerary := ℕ → Fin 2

/-- The weighted distance between one-sided binary itineraries is the sum over all `j ≥ 0`
of `2⁻¹ ^ j` times the absolute real difference of their digits at `j`.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, (11.24), p. 300)][teschlODEpreliminary]. -/
noncomputable def weightedDistance (s t : Itinerary) : ℝ :=
  ∑' j : ℕ, (2 : ℝ)⁻¹ ^ j * |((s j).val : ℝ) - (t j).val|

private theorem abs_digit_sub_eq (a b : Fin 2) :
    |(a.val : ℝ) - b.val| = if a = b then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> norm_num

private theorem weight_nonneg (j : ℕ) : 0 ≤ (2 : ℝ)⁻¹ ^ j := by positivity

private theorem weight_le_one (j : ℕ) : (2 : ℝ)⁻¹ ^ j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem term_le_weight (s t : Itinerary) (j : ℕ) :
    (2 : ℝ)⁻¹ ^ j * |((s j).val : ℝ) - (t j).val| ≤ (2 : ℝ)⁻¹ ^ j := by
  rw [abs_digit_sub_eq]
  split
  · simpa only [mul_zero] using weight_nonneg j
  · rw [mul_one]

private theorem summable_weights : Summable (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ j) := by
  simpa only [one_div] using summable_geometric_two

/-- The series defining the weighted distance converges for all pairs of binary itineraries.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, (11.24), p. 300; §11.5, geometric comparison in Lemma 11.6, p. 302)]
[teschlODEpreliminary]. -/
theorem summable_weightedDistance (s t : Itinerary) :
    Summable (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ j * |((s j).val : ℝ) - (t j).val|) :=
  .of_nonneg_of_le (fun _ ↦ by positivity) (term_le_weight s t) summable_weights

/-- The metric structure on binary itineraries obtained from the countable product of the
binary digit metrics (distance zero for equal digits and one otherwise). Its distance is the
weighted digit series and its topology is the usual product of the discrete digit topologies.
It is not installed globally on the function type.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, (11.24), p. 300; §11.5, (11.28) and the following metric assertion,
p. 302)][teschlODEpreliminary]. -/
@[instance_reducible]
noncomputable def metricSpace : MetricSpace Itinerary := by
  let d : MetricSpace (Fin 2) := MetricSpace.induced (fun a : Fin 2 ↦ (a.val : ℝ))
    (by
      intro a b h
      change (a.val : ℝ) = (b.val : ℝ) at h
      exact Fin.eq_of_val_eq (by exact_mod_cast h)) inferInstance
  have hd : @DiscreteTopology (Fin 2) d.toUniformSpace.toTopologicalSpace :=
    @DiscreteTopology.of_forall_le_dist (Fin 2) d.toPseudoMetricSpace 1 one_pos (by
      intro a b h
      change 1 ≤ |(a.val : ℝ) - b.val|
      rw [abs_digit_sub_eq, ite_eq_right h])
  have htop : (inferInstance : TopologicalSpace (Fin 2)) =
      d.toUniformSpace.toTopologicalSpace :=
    (DiscreteTopology.eq_bot (α := Fin 2)).trans (@DiscreteTopology.eq_bot _ _ hd).symm
  exact @PiCountable.metricSpace ℕ _ (fun _ ↦ Fin 2) (fun _ ↦ d.replaceTopology htop)

attribute [local instance] metricSpace

/-- The distance of the metric structure on one-sided binary itineraries equals the full
weighted series, including the zeroth coordinate. Consequently the ordinary metric-space
laws hold for this sum.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, (11.24), p. 300; §11.5, (11.28) and the following metric assertion,
p. 302)][teschlODEpreliminary]. -/
theorem dist_eq_weightedDistance (s t : Itinerary) : dist s t = weightedDistance s t := by
  change (∑' j : ℕ, min ((2 : ℝ)⁻¹ ^ Encodable.encode j)
    |((s j).val : ℝ) - (t j).val|) = _
  unfold weightedDistance
  refine tsum_congr fun j ↦ ?_
  rw [Encodable.encode_nat, abs_digit_sub_eq]
  by_cases h : s j = t j
  · simp only [h, ↓reduceIte, min_eq_right (weight_nonneg j), mul_zero]
  · simp only [ite_eq_right h, min_eq_left (weight_le_one j), mul_one]

/-- If two binary itineraries agree at all indices `j ≤ n`, including index `n`, their
weighted distance is at most `2⁻¹ ^ n`.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.5, Lemma 11.6 specialized to two symbols, p. 302)][teschlODEpreliminary]. -/
theorem weightedDistance_le_of_prefix_eq {s t : Itinerary} {n : ℕ}
    (h : ∀ j ≤ n, s j = t j) : weightedDistance s t ≤ (2 : ℝ)⁻¹ ^ n := by
  let f : ℕ → ℝ := fun j ↦ if n < j then (2 : ℝ)⁻¹ ^ j else 0
  have hf : Summable f := .of_nonneg_of_le
    (fun j ↦ by dsimp [f]; split <;> positivity)
    (fun j ↦ by
      dsimp [f]
      split
      · exact le_rfl
      · exact weight_nonneg j) summable_weights
  calc
    weightedDistance s t ≤ ∑' j, f j := by
      refine (summable_weightedDistance s t).tsum_le_tsum (fun j ↦ ?_) hf
      by_cases hj : n < j
      · simpa only [f, ite_eq_left hj] using term_le_weight s t j
      · simp [f, hj, h j (Nat.le_of_not_gt hj)]
    _ = (2 : ℝ)⁻¹ ^ n := by
      simp only [f, ← Nat.succ_le_iff, tsum_geometric_inv_two_ge, pow_succ]
      ring

/-- If two binary itineraries disagree at some index `j ≤ n`, their weighted distance
is at least `2⁻¹ ^ n`.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.5, Lemma 11.6 specialized to two symbols, p. 302)][teschlODEpreliminary]. -/
theorem le_weightedDistance_of_ne {s t : Itinerary} {j n : ℕ} (h : s j ≠ t j) (hjn : j ≤ n) :
    (2 : ℝ)⁻¹ ^ n ≤ weightedDistance s t := by
  have hterm := (summable_weightedDistance s t).le_tsum j fun k _ ↦ by positivity
  rw [abs_digit_sub_eq, ite_eq_right h, mul_one] at hterm
  calc
    (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ j := by
      rw [inv_pow, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hjn
    _ ≤ weightedDistance s t := hterm

/-- The one-sided shift discards digit zero: the new digit at `j` is the old digit at `j + 1`.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, shift definition between (11.23) and (11.24), p. 300)][teschlODEpreliminary]. -/
def shift (s : Itinerary) : Itinerary := fun j ↦ s (j + 1)

/-- The one-sided shift on binary itineraries is 2-Lipschitz for the weighted digit metric, and
in particular is uniformly continuous.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§11.4, (11.25), p. 300)][teschlODEpreliminary]. -/
theorem lipschitzWith_shift : LipschitzWith 2 shift := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  simp only [dist_eq_weightedDistance, NNReal.coe_ofNat]
  have hsplit := (summable_weightedDistance s t).tsum_eq_zero_add
  change weightedDistance s t = _ at hsplit
  have htail : (∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * |((s (j + 1)).val : ℝ) - (t (j + 1)).val|) =
      (2 : ℝ)⁻¹ * weightedDistance (shift s) (shift t) := by
    rw [weightedDistance, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    simp only [pow_succ, shift]
    ring
  rw [htail] at hsplit
  have hfirst : 0 ≤ (2 : ℝ)⁻¹ ^ (0 : ℕ) * |((s 0).val : ℝ) - (t 0).val| := by positivity
  linarith

end SymbolicDynamics.BinaryDigitMetric
