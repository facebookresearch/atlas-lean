/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
public import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Interval.Set.Monotone

/-!
# A finite outer measure that distinguishes finite and infinite sets

Charge one for every nonempty finite set and a fixed amount for every infinite set. Continuity
of set values can fail in both monotone directions, even though the charge is bounded. A pair
of points already detects every nontrivial failure of the Carathéodory splitting condition.
-/

public section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace MeasureTheory

open scoped Classical in
private noncomputable def sizeCharge {X : Type*} (b : ℝ≥0) (s : Set X) : ℝ≥0∞ :=
  if s = ∅ then 0 else if s.Finite then 1 else b

private lemma charge_one {X : Type*} {b : ℝ≥0} {s : Set X} (h : s.Nonempty) (hs : s.Finite) :
    sizeCharge b s = 1 := by simp [sizeCharge, h.ne_empty, hs]

private lemma charge_large {X : Type*} {b : ℝ≥0} {s : Set X} (h : s.Infinite) :
    sizeCharge b s = b := by simp [sizeCharge, h.nonempty.ne_empty, h]

private lemma charge_ge_one {X : Type*} {b : ℝ≥0} (hb : 1 ≤ b) {s : Set X} (h : s.Nonempty) :
    1 ≤ sizeCharge b s := by
  by_cases hs : s.Finite
  · rw [charge_one h hs]
  · rw [charge_large hs]; exact_mod_cast hb

private lemma charge_le_large {X : Type*} {b : ℝ≥0} (hb : 1 ≤ b) (s : Set X) :
    sizeCharge b s ≤ b := by
  by_cases h : s = ∅
  · simp [sizeCharge, h]
  · by_cases hs : s.Finite
    · rw [charge_one (nonempty_iff_ne_empty.mpr h) hs]; exact_mod_cast hb
    · rw [charge_large hs]

/-- **An outer measure charging one on nonempty finite sets and $b\ge1$ on infinite sets.**
Fix a set $X$ and a finite real number $b\ge1$. An outer measure on $X$ assigns mass zero to
the empty set, one to every nonempty finite set, and $b$ to each infinite set.

Source: the example for $b=2$ on the positive integers is given in the hint on p. 421 to the
question posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §4.6, Exercise 4.17(1), p. 41, https://bass.math.uconn.edu/. The parameter and
arbitrary underlying set are derived here. -/
@[expose] noncomputable def finiteInfiniteOuterCharge (X : Type*) (b : ℝ≥0) (hb : 1 ≤ b) :
    OuterMeasure X where
  measureOf s := by
    classical
    exact if s = ∅ then 0 else if s.Finite then 1 else b
  empty := by simp
  mono := by
    intro s t hst
    change sizeCharge b s ≤ sizeCharge b t
    by_cases h : s = ∅
    · simp [h, sizeCharge]
    · by_cases hs : s.Finite
      · rw [charge_one (nonempty_iff_ne_empty.mpr h) hs]
        exact charge_ge_one hb ((nonempty_iff_ne_empty.mpr h).mono hst)
      · rw [charge_large hs, charge_large (fun ht ↦ hs (ht.subset hst))]
  iUnion_nat := by
    intro s hd
    change sizeCharge b (⋃ i, s i) ≤ ∑' i, sizeCharge b (s i)
    have hterm (i : ℕ) := le_tsum (fun j ↦ sizeCharge b (s j)) i
    by_cases hi : ∃ i, (s i).Infinite
    · obtain ⟨i, hi⟩ := hi
      exact (charge_le_large hb _).trans ((charge_large hi).symm.le.trans (hterm i))
    push Not at hi
    by_cases htop : (∑' i, sizeCharge b (s i)) = ∞
    · rw [htop]; exact le_top
    have hsupp := ENNReal.finite_const_le_of_tsum_ne_top htop (ε := 1) one_ne_zero
    have hn : {i | (s i).Nonempty}.Finite := hsupp.subset fun i h ↦ charge_ge_one hb h
    have hf : (⋃ i, s i).Finite := (finite_iUnion_iff hd).mpr ⟨hi, hn⟩
    by_cases hu : (⋃ i, s i).Nonempty
    · obtain ⟨x, hx⟩ := hu
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rw [charge_one ⟨x, hx⟩ hf]
      exact (charge_ge_one hb ⟨x, hxi⟩).trans (hterm i)
    · simp [sizeCharge, not_nonempty_iff_eq_empty.mp hu]

/-- **Only the empty and full sets are Carathéodory measurable for the finite/infinite charge.**
For every parameter $b\ge1$ in the finite/infinite outer charge on $X$, a subset is
Carathéodory measurable exactly when it is empty or equals $X$. A two-point test set
straddling any other subset has charge one, although its two pieces have charge one each.

Source: derived here for the outer measure modeled on the hint on p. 421 for the question
posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0,
§4.6, Exercise 4.17(1), p. 41, https://bass.math.uconn.edu/. -/
theorem finiteInfiniteOuterCharge_caratheodory_iff {X : Type*} {b : ℝ≥0} (hb : 1 ≤ b) (s : Set X) :
    MeasurableSet[(finiteInfiniteOuterCharge X b hb).caratheodory] s ↔ s = ∅ ∨ s = univ := by
  let : MeasurableSpace X := (finiteInfiniteOuterCharge X b hb).caratheodory
  constructor
  · intro hs
    by_contra! h
    obtain ⟨x, hx⟩ := h.1
    obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem s).mp h.2
    let t : Set X := {x, y}
    have ht : t.Finite := by simp [t]
    have h1 : x ∈ t := by simp [t]
    have h2 : y ∈ t := by simp [t]
    have H := ((OuterMeasure.isCaratheodory_iff _).mp hs) t
    change sizeCharge b t = sizeCharge b (t ∩ s) + sizeCharge b (t \ s) at H
    rw [charge_one ⟨x, h1⟩ ht, charge_one (s := t ∩ s) ⟨x, h1, hx⟩ (ht.subset inter_subset_left),
      charge_one (s := t \ s) ⟨y, h2, hy⟩ (ht.subset sdiff_subset)] at H
    norm_num at H
  · rintro (rfl | rfl)
    · exact MeasurableSet.empty
    · exact MeasurableSet.univ

/-- **One finite outer measure fails continuity along increasing and decreasing sequences.**
On the natural numbers assign mass two to infinite sets and one to nonempty finite sets.
The initial segments $\{0,\ldots,n\}$ increase to the whole space but their masses do not
converge to its mass. The tails $\{n,n+1,\ldots\}$ decrease to the empty set but their
masses do not converge to zero.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §4.6, Exercise 4.17(1), p. 41, https://bass.math.uconn.edu/. The hint on p. 421
gives both the three set values and the two sequences; here indexing starts at zero. -/
theorem finiteInfiniteOuterCharge_not_continuous_monotone :
    let m := finiteInfiniteOuterCharge ℕ 2 (by norm_num)
    m univ = 2 ∧ Monotone (Iic : ℕ → Set ℕ) ∧ (⋃ n : ℕ, Iic n) = univ ∧
      ¬Tendsto (fun n : ℕ ↦ m (Iic n)) atTop (𝓝 (m univ)) ∧
      Antitone (Ici : ℕ → Set ℕ) ∧ (⋂ n : ℕ, Ici n) = ∅ ∧
      ¬Tendsto (fun n : ℕ ↦ m (Ici n)) atTop (𝓝 (m ∅)) := by
  let m := finiteInfiniteOuterCharge ℕ 2 (by norm_num)
  have hall : m univ = 2 := charge_large infinite_univ
  have low (n : ℕ) : m (Iic n) = 1 := charge_one (nonempty_Iic (a := n)) (finite_Iic n)
  have high (n : ℕ) : m (Ici n) = 2 := charge_large (Ici_infinite n)
  refine ⟨hall, monotone_Iic, iUnion_Iic, ?_, antitone_Ici, ?_, ?_⟩
  · change ¬Tendsto (fun n : ℕ ↦ m (Iic n)) atTop (𝓝 (m univ))
    simp only [low, hall]
    intro h
    have := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h
    norm_num at this
  · ext k; simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false]; exact fun h ↦ by
      have := h (k + 1); omega
  · change ¬Tendsto (fun n : ℕ ↦ m (Ici n)) atTop (𝓝 (m ∅))
    simp only [high, measure_empty]
    intro h
    have := tendsto_nhds_unique (tendsto_const_nhds (x := (2 : ℝ≥0∞))) h
    norm_num at this

/-- **Above charge one, no measure on any σ-algebra on ℕ induces this outer measure.**
If the charge $b$ of infinite sets is greater than one, there is no measure on the natural
numbers, for any choice of measurable sets, whose outer measure is the finite/infinite charge.
Indeed, the outer measure of an actual measure is continuous from below on arbitrary subsets.

Source: derived here by combining the construction in the hint on p. 421 with the contrast
posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0,
§4.6, Exercise 4.17(1)–(2), p. 41, https://bass.math.uconn.edu/. The continuity statement
for a measure is already available in Mathlib, even without a bound on total mass. -/
theorem finiteInfiniteOuterCharge_ne_toOuterMeasure {b : ℝ≥0} (hb : 1 < b)
    (m : MeasurableSpace ℕ) (μ : @Measure ℕ m) :
    finiteInfiniteOuterCharge ℕ b hb.le ≠ μ.toOuterMeasure := by
  let : MeasurableSpace ℕ := m
  intro he
  have hval (s : Set ℕ) : μ s = sizeCharge b s :=
    (congrArg (fun m : OuterMeasure ℕ ↦ m s) he).symm
  have h := monotone_Iic.measure_iUnion (μ := μ) (ι := ℕ)
  rw [iUnion_Iic, hval, charge_large infinite_univ] at h
  have hlow (n : ℕ) : μ (Iic n) = 1 := (hval _).trans (charge_one nonempty_Iic (finite_Iic n))
  simp only [hlow, iSup_const] at h
  exact (show (1 : ℝ≥0∞) < b by exact_mod_cast hb).ne' h

end MeasureTheory
