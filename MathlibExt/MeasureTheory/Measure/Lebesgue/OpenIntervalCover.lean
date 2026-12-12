/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Logic.Encodable.Lattice
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.MeasureTheory.Measure.Regular
import MathlibExt.MeasureTheory.Measure.VitaliNonmeasurable

/-!
# Lebesgue outer measure through covers by open intervals

Lebesgue measure on arbitrary subsets of the line is its associated outer measure. Express it
as an infimum of covering lengths without a measurability assumption on the covered set.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/.
-/

public section

open Set MeasureTheory
open scoped ENNReal Function

namespace Real

/-- **Disjoint interval decomposition of an open subset of the line.** For an open
$U\subseteq\mathbb R$, one can choose pairwise disjoint open intervals $I_n$ with $U=\bigcup_n I_n$.
The intervals may be empty, rays or the whole line.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/.
See [NTNU TMA4225, *A note on outer
measure*](https://wiki.math.ntnu.no/_media/tma4225/2024h/lebesgue.pdf), Lemma 2, p. 1. -/
theorem exists_disjoint_open_intervals {U : Set ℝ} (ho : IsOpen U) :
    ∃ I : ℕ → Set ℝ, (∀ n, IsOpen (I n) ∧ (I n).OrdConnected) ∧
      Pairwise (Disjoint on I) ∧ ⋃ n, I n = U := by
  classical
  let C := range (fun x : U ↦ connectedComponentIn U x.val)
  let V : C → Set ℝ := Subtype.val
  have hv (i : C) : IsOpen (V i) ∧ (V i).OrdConnected ∧ (V i).Nonempty := by
    obtain ⟨x, hx⟩ := i.property
    change IsOpen i.val ∧ i.val.OrdConnected ∧ i.val.Nonempty
    rw [← hx]
    exact ⟨ho.connectedComponentIn, isPreconnected_connectedComponentIn.ordConnected,
      ⟨_, mem_connectedComponentIn x.property⟩⟩
  have hd : Pairwise (Disjoint on V) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    apply hij
    apply Subtype.ext
    obtain ⟨a, ha⟩ := i.property
    obtain ⟨b, hb⟩ := j.property
    change x ∈ i.val at hxi
    change x ∈ j.val at hxj
    rw [← ha] at hxi
    rw [← hb] at hxj
    exact ha.symm.trans ((connectedComponentIn_eq hxi).trans
      ((connectedComponentIn_eq hxj).symm.trans hb))
  let _ : Countable C := hd.countable_of_isOpen_disjoint (fun i ↦ (hv i).1) (fun i ↦ (hv i).2.2)
  let _ := Encodable.ofCountable C
  refine ⟨fun n ↦ ⋃ i ∈ Encodable.decode₂ C n, V i, fun n ↦ Encodable.iUnion_decode₂_cases
    (C := fun s : Set ℝ ↦ IsOpen s ∧ s.OrdConnected) (n := n)
    ⟨isOpen_empty, ordConnected_empty⟩ (fun i ↦ ⟨(hv i).1, (hv i).2.1⟩),
    Encodable.iUnion_decode₂_disjoint_on hd, ?_⟩
  rw [Encodable.iUnion_decode₂]
  apply Subset.antisymm
  · apply iUnion_subset
    rintro ⟨_, x, rfl⟩
    exact connectedComponentIn_subset U x.val
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨connectedComponentIn U x, ⟨⟨x, hx⟩, rfl⟩⟩, mem_connectedComponentIn hx⟩

/-- **Open interval covers below a prescribed length budget.** If the Lebesgue outer measure
of $A\subseteq\mathbb R$ is strictly less than $r\in[0,\infty]$, there is a sequence of
pairwise disjoint open intervals covering $A$ whose lengths sum to less than $r$. Empty and
unbounded intervals are allowed; lengths are their Lebesgue measures.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/.
For the ingredients of the strict-budget cover, see [NTNU TMA4225, *A note on outer
measure*](https://wiki.math.ntnu.no/_media/tma4225/2024h/lebesgue.pdf), Lemmas 1–2 and
Proposition 3, p. 1. -/
theorem exists_disjoint_interval_cover_lt {A : Set ℝ} {r : ℝ≥0∞} (hr : volume A < r) :
    ∃ I : ℕ → Set ℝ, (∀ n, IsOpen (I n) ∧ (I n).OrdConnected) ∧ Pairwise (Disjoint on I) ∧
      A ⊆ ⋃ n, I n ∧ (∑' n, volume (I n)) < r := by
  obtain ⟨U, hAU, ho, hUr⟩ := A.exists_isOpen_lt_of_lt r hr
  obtain ⟨I, hi, hd, hu⟩ := exists_disjoint_open_intervals ho
  refine ⟨I, hi, hd, hu ▸ hAU, ?_⟩
  rwa [← measure_iUnion hd (fun n ↦ (hi n).1.measurableSet), hu]

/-- **Infimum of lengths of open interval covers.** For every $A\subseteq\mathbb R$, its
Lebesgue outer measure equals the infimum of $\sum_n |I_n|$ over sequences of open intervals
whose union contains $A$. Here $|I_n|$ is Lebesgue length; empty or unbounded intervals are
allowed and all sums are extended nonnegative.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/.
See [NTNU TMA4225, *A note on outer
measure*](https://wiki.math.ntnu.no/_media/tma4225/2024h/lebesgue.pdf), proof of Lemma 1, p. 1,
for the interval-cover infimum. -/
theorem volume_eq_iInf_open_interval_cover (A : Set ℝ) : volume A =
    ⨅ (I : ℕ → Set ℝ) (_ : ∀ n, IsOpen (I n) ∧ (I n).OrdConnected) (_ : A ⊆ ⋃ n, I n),
      ∑' n, volume (I n) := by
  apply le_antisymm
  · exact le_iInf fun I ↦ le_iInf fun _ ↦ le_iInf fun hc ↦
      (measure_mono hc).trans (measure_iUnion_le I)
  · by_contra! h
    obtain ⟨I, hI, _, hc, hr⟩ := exists_disjoint_interval_cover_lt h
    exact hr.not_ge (iInf_le_of_le I (iInf_le_of_le hI (iInf_le _ hc)))

/-- **Failure of additivity for arbitrary subsets.** There exist disjoint sets $A,B\subseteq
\mathbb R$ for which the outer measure of $A\cup B$ is strictly smaller than the sum of their
outer measures.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282,
https://measure.axler.net/.
See C. Heil, [§1.7, “A Nonmeasurable
Set”](https://heil.math.gatech.edu/6337/spring11/section1.7.pdf), Example 1.50, p. 32. -/
theorem exists_disjoint_volume_union_lt_add : ∃ A B : Set ℝ, Disjoint A B ∧
    volume (A ∪ B) < volume A + volume B := by
  obtain ⟨S, hS⟩ := vitali_nonmeasurable
  obtain ⟨n, hn⟩ : ∃ n, ¬ NullMeasurableSet (S ∩ spanningSets volume n) volume := by
    by_contra! hall
    apply hS
    simpa only [← inter_iUnion, iUnion_spanningSets, inter_univ] using NullMeasurableSet.iUnion hall
  let A := S ∩ spanningSets volume n
  let H := toMeasurable volume A
  have hA : A ⊆ H := subset_toMeasurable volume A
  have hfin : volume A ≠ ⊤ := (measure_mono inter_subset_right).trans_lt
    (measure_spanningSets_lt_top volume n) |>.ne
  have hpos : volume (H \ A) ≠ 0 := by
    intro hz
    apply hn
    exact (measurableSet_toMeasurable volume A).nullMeasurableSet.congr (by
      rw [ae_eq_set]
      refine ⟨hz, ?_⟩
      change volume (A \ H) = 0
      rw [sdiff_eq_empty.mpr hA, measure_empty])
  refine ⟨A, H \ A, disjoint_sdiff_right, ?_⟩
  have hU : A ∪ (H \ A) = H := by ext x; by_cases hx : x ∈ A <;> simp_all
  rw [hU, measure_toMeasurable]
  exact ENNReal.lt_add_right hfin hpos

end Real
