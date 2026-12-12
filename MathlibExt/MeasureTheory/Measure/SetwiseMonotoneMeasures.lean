/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Order.Interval.Set.Infinite

/-!
# Set values of monotone limits of measures

For increasing measures the countably additive setwise supremum is their supremum in the
measure lattice. For a decreasing sequence the analogous argument for the infimum needs a
finite bound. Counting mass moving out along the natural numbers shows where the argument fails.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- **The supremum of upward-directed measures is computed on measurable sets.**
For any family of measures directed upwards in the measure order, evaluation of its
lattice supremum at a measurable set equals the supremum of the individual values there. In
particular the setwise limit of an increasing sequence on measurable sets defines a measure.

Source: derived here. The increasing-sequence question is posed as an exercise in Richard F.
Bass, *Real Analysis for Graduate Students*, version 5.0, §3.2, Exercise 3.7, p. 21,
https://bass.math.uconn.edu/. The exercise supplies a limit interchange for nonnegative series;
the extension here to directed families of arbitrary cardinality uses finite subsums. -/
theorem iSup_measure_apply_of_directed {ι : Type*} {μ : ι → Measure X}
    (hd : Directed (· ≤ ·) μ) {s : Set X} (hs : MeasurableSet s) :
    (⨆ i, μ i) s = ⨆ i, μ i s := by
  have hu {f : ℕ → Set X} (hm : ∀ n, MeasurableSet (f n)) (hp : Pairwise fun n k ↦
      Disjoint (f n) (f k)) : (⨆ i, μ i (⋃ n, f n)) = ∑' n, ⨆ i, μ i (f n) := by
    have hsum (t : Finset ℕ) := ENNReal.finsetSum_iSup (s := t) (f := fun n i ↦ μ i (f n))
      (fun i j ↦ by
        obtain ⟨k, hi, hj⟩ := hd i j
        exact ⟨k, fun n ↦ ⟨hi (f n), hj (f n)⟩⟩)
    simp_rw [measure_iUnion hp hm, tsum_eq_iSup_sum, hsum]
    exact iSup_comm
  let ν := Measure.ofMeasurable (fun t _ ↦ ⨆ i, μ i t) (by simp) (fun {_} hm hp ↦ hu hm hp)
  have hν (t : Set X) (ht : MeasurableSet t) : ν t = ⨆ i, μ i t :=
    Measure.ofMeasurable_apply _ ht
  have he : (⨆ i, μ i) = ν := le_antisymm
    (iSup_le fun i ↦ Measure.le_iff.mpr fun t ht ↦ hν t ht ▸ le_iSup (fun j ↦ μ j t) i)
    (Measure.le_iff.mpr fun t ht ↦ hν t ht ▸ iSup_le fun i ↦ (le_iSup μ i) t)
  rw [he, hν s hs]

private theorem iInf_measure_apply_of_finite_first {μ : ℕ → Measure X} (hd : Antitone μ)
    (h0 : μ 0 univ ≠ ∞) {s : Set X} (hs : MeasurableSet s) :
    (⨅ n, μ n) s = ⨅ n, μ n s := by
  have hu {f : ℕ → Set X} (hm : ∀ n, MeasurableSet (f n)) (hp : Pairwise fun n k ↦
      Disjoint (f n) (f k)) : (⨅ i, μ i (⋃ n, f n)) = ∑' n, ⨅ i, μ i (f n) := by
    have hfin : (∫⁻ n, μ 0 (f n) ∂Measure.count) ≠ ∞ := by
      rw [lintegral_count, ← measure_iUnion hp hm]
      exact ne_top_of_le_ne_top h0 (measure_mono (subset_univ _))
    have H := lintegral_iInf (μ := Measure.count) (f := fun i n ↦ μ i (f n))
      (fun _ ↦ Measurable.of_discrete) (fun _ _ hij n ↦ hd hij (f n)) hfin
    simpa only [lintegral_count, measure_iUnion hp hm] using H.symm
  let ν := Measure.ofMeasurable (fun t _ ↦ ⨅ i, μ i t) (by simp) (fun {_} hm hp ↦ hu hm hp)
  have hν (t : Set X) (ht : MeasurableSet t) : ν t = ⨅ i, μ i t :=
    Measure.ofMeasurable_apply _ ht
  have he : (⨅ i, μ i) = ν := le_antisymm
    (Measure.le_iff.mpr fun t ht ↦ hν t ht ▸ le_iInf fun i ↦ (iInf_le μ i) t)
    (le_iInf fun i ↦ Measure.le_iff.mpr fun t ht ↦ hν t ht ▸ iInf_le (fun j ↦ μ j t) i)
  rw [he, hν s hs]

/-- **A decreasing sequence of measures with a finite member has a setwise lattice infimum.**
Let a sequence of measures decrease in the measure order, and suppose at least one member
has finite total mass. On each measurable set the lattice infimum equals the infimum of the
sequence of masses. Thus these setwise limits are the values of a countably additive measure.

Source: the case with finite first member is posed as an exercise in Richard F. Bass, *Real
Analysis for Graduate Students*, version 5.0, §3.2, Exercise 3.7, p. 21,
https://bass.math.uconn.edu/. The exercise gives a dominated limit rule for series. Discarding
a finite initial segment and identifying the measure as a lattice infimum are derived here. -/
theorem iInf_measure_apply_of_antitone_finite_member {μ : ℕ → Measure X} (hd : Antitone μ)
    (hfin : ∃ k, μ k univ ≠ ∞) {s : Set X} (hs : MeasurableSet s) :
    (⨅ n, μ n) s = ⨅ n, μ n s := by
  obtain ⟨k, hk⟩ := hfin
  have H := iInf_measure_apply_of_finite_first (μ := fun n ↦ μ (n + k))
    (fun _ _ h ↦ hd (Nat.add_le_add_right h k)) (by simpa using hk) hs
  have hm : Antitone (fun n ↦ μ n s) := fun _ _ h ↦ hd h s
  simpa only [hd.iInf_nat_add, hm.iInf_nat_add] using H

/-- **Decreasing counting measures on tails need not have a setwise limit measure.**
Restrict counting measure on the naturals to the tails $\{n,n+1,\ldots\}$. The measures decrease,
but no measure agrees with their setwise infimum on all sets: it would have to vanish on each
singleton while assigning infinite mass to the entire space. Each term is σ-finite.

Source: derived here to show why the finite-mass hypothesis matters in the decreasing case
posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0,
§3.2, Exercise 3.7, p. 21, https://bass.math.uconn.edu/. The exercise includes finite initial
mass in that case; the obstruction on counting measure is supplied here. -/
theorem not_exists_measure_setwise_inf_counting_tails :
    let μ (n : ℕ) := (Measure.count : Measure ℕ).restrict (Ici n)
    Antitone μ ∧ ¬∃ ν : Measure ℕ, ∀ s : Set ℕ, ν s = ⨅ n, μ n s := by
  let μ (n : ℕ) := (Measure.count : Measure ℕ).restrict (Ici n)
  refine ⟨fun _ _ h ↦ Measure.count.restrict_mono_set (Ici_subset_Ici.mpr h), ?_⟩
  rintro ⟨ν, hv⟩
  have hsing (i : ℕ) : ν {i} = 0 := by
    apply le_antisymm _ bot_le
    rw [hv]
    apply (iInf_le (fun n ↦ μ n {i}) (i + 1)).trans
    have he : {i} ∩ Ici (i + 1) = (∅ : Set ℕ) := by ext k; simp
    simp [μ, Measure.restrict_apply (measurableSet_singleton i), he]
  have hzero : ν univ = 0 := by
    rw [← iUnion_of_singleton ℕ, measure_iUnion (fun i j h ↦ disjoint_singleton.mpr h)
      (fun i ↦ measurableSet_singleton i)]
    simp [hsing]
  have hinf (n : ℕ) : μ n univ = ∞ := by
    exact (Measure.restrict_apply_univ _).trans (Measure.count_apply_infinite (Ici_infinite n))
  have H : ν univ = ⨅ n, μ n univ := hv univ
  simp only [hzero, hinf, iInf_const] at H
  exact ENNReal.zero_ne_top H

end MeasureTheory
