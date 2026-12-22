/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.Natarajan
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Ring

/-! # Natarajan's lemma

The binomial-sum upper bound for multiclass labelings, with its polynomial and
binary refinements.

A concept class of Natarajan dimension at most `d`, over a finite label type of
cardinality `k`, realizes at most
`∑ i ∈ Finset.range (d + 1), n.choose i * (k.choose 2) ^ i` distinct evaluation
vectors on `n` sample points. The proof inducts on the sample, splitting off
one point: tails extending with several labels are counted again in branch
classes indexed by unordered label pairs, whose dimension drops by one, and
Pascal's rule closes the induction. The general case applies this to the
finite class of realized labelings, relabeled through `β ≃ Fin k`. A
shattering of that class gives distinct sample points and lifts to `C`
through witness concepts.

## Main statements

- `natarajan_lemma_sum`: the binomial-sum bound with polynomial and binary
  refinements.

Sources: D. Haussler and P. M. Long, "A generalization of Sauer's lemma",
J. Combin. Theory Ser. A 71 (1995), 219–240, for the binomial-sum bound and
its proof; B. K. Natarajan, "On Learning Sets and Functions",
*Machine Learning* 4 (1989), 67–97; S. Shalev-Shwartz and S. Ben-David,
*Understanding Machine Learning: From Theory to Algorithms*,
Cambridge University Press, 2014, Chapter 29, for the polynomial form
`n ^ d * k ^ (2 * d)`. This module proves the weaker polynomial bound
`(n + 1) ^ d * k ^ (2 * d)`. The source's form is `natarajan_lemma` in the
imported `CSLibExt.MachineLearning.PACLearning.Natarajan` module and requires
a nonempty sample.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

open scoped BigOperators

/-- The binomial-sum bound: at most this many evaluation vectors. -/
private abbrev boundSum (n d k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (d + 1), n.choose i * (k.choose 2) ^ i

/-- The Sauer–Shelah sum: the binomial sum for binary labels. -/
private abbrev sauerSum (n d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (d + 1), n.choose i

/-- Every count `s` is at most one plus the number of unordered pairs. -/
private theorem le_one_add_choose_two (s : ℕ) : s ≤ 1 + s.choose 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h2 : (2 : ℕ) = 1 + 1 := rfl
    rw [h2, Nat.choose_succ_succ', Nat.choose_one_right, ← h2]
    omega

/-- Pascal's rule for the binomial sum: peeling the top index. -/
private theorem pascal_sum (n d c : ℕ) :
    ∑ i ∈ Finset.range (d + 1 + 1), (n + 1).choose i * c ^ i =
      (∑ i ∈ Finset.range (d + 1 + 1), n.choose i * c ^ i) +
        c * ∑ i ∈ Finset.range (d + 1), n.choose i * c ^ i := by
  have hterm : ∀ k : ℕ, (n + 1).choose (k + 1) * c ^ (k + 1) =
      n.choose (k + 1) * c ^ (k + 1) + c * (n.choose k * c ^ k) := by
    intro k
    rw [Nat.choose_succ_succ', pow_succ]
    ring
  rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ' _ (d + 1)]
  simp only [Nat.choose_zero_right, pow_zero, mul_one]
  have hsum : (∑ k ∈ Finset.range (d + 1), (n + 1).choose (k + 1) * c ^ (k + 1)) =
      (∑ k ∈ Finset.range (d + 1), n.choose (k + 1) * c ^ (k + 1)) +
        c * ∑ k ∈ Finset.range (d + 1), n.choose k * c ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => hterm k)
  rw [hsum]
  ring

/-- The binomial sum at `d = 0` is `1`. -/
private theorem boundSum_zero_right (n c : ℕ) :
    ∑ i ∈ Finset.range (0 + 1), n.choose i * c ^ i = 1 := by
  have h01 : (0 + 1 : ℕ) = 1 := rfl
  rw [h01, Finset.sum_range_one]
  simp

/-- The binomial sum at `n = 0` is `1`. -/
private theorem boundSum_zero_left (d c : ℕ) :
    ∑ i ∈ Finset.range (d + 1), Nat.choose 0 i * c ^ i = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    have hpos : 0 < b := by omega
    rw [Nat.choose_eq_zero_of_lt hpos]
    simp
  · intro h
    rw [Finset.mem_range] at h
    omega

/-- The Sauer–Shelah sum is at most `(n + 1) ^ d`. -/
private theorem sauerSum_le (n d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), n.choose i ≤ (n + 1) ^ d := by
  have hexp : (n + 1) ^ d = ∑ i ∈ Finset.range (d + 1), d.choose i * n ^ i := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [one_pow, mul_one, Nat.cast_id]
    exact mul_comm _ _
  rw [hexp]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  have hpos : 0 < d.choose i := Nat.choose_pos (by omega)
  have h1 : 1 ≤ d.choose i := by omega
  calc n.choose i ≤ n ^ i := Nat.choose_le_pow n i
    _ ≤ d.choose i * n ^ i := le_mul_of_one_le_left (Nat.zero_le _) h1

/-- For `1 ≤ k`, the binomial sum is at most the Sauer–Shelah sum times `k ^ (2 * d)`. -/
private theorem boundSum_le_sauerMul (k d n : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range (d + 1), n.choose i * (k.choose 2) ^ i) ≤
      (∑ i ∈ Finset.range (d + 1), n.choose i) * k ^ (2 * d) := by
  by_cases hc : k.choose 2 = 0
  · have hB : (∑ i ∈ Finset.range (d + 1), n.choose i * (k.choose 2) ^ i) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        rw [hc, zero_pow hb]
        simp
      · intro h
        rw [Finset.mem_range] at h
        omega
    rw [hB]
    have h0 : (0 : ℕ) ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
    have hS : 1 ≤ ∑ i ∈ Finset.range (d + 1), n.choose i := by
      have hle := Finset.single_le_sum (s := Finset.range (d + 1))
        (f := fun i => n.choose i) (fun i _ => Nat.zero_le _) h0
      simpa [Nat.choose_zero_right] using hle
    have hpow : 1 ≤ k ^ (2 * d) := one_le_pow₀ hk
    calc (1 : ℕ) = 1 * 1 := (mul_one 1).symm
      _ ≤ _ := Nat.mul_le_mul hS hpow
  · have hc1 : 1 ≤ k.choose 2 := by omega
    have hterm : ∀ i ∈ Finset.range (d + 1),
        n.choose i * (k.choose 2) ^ i ≤ n.choose i * k ^ (2 * d) := by
      intro i hi
      rw [Finset.mem_range] at hi
      refine Nat.mul_le_mul le_rfl ?_
      calc (k.choose 2) ^ i ≤ (k.choose 2) ^ d :=
            Nat.pow_le_pow_right hc1 (by omega)
        _ ≤ (k ^ 2) ^ d := Nat.pow_le_pow_left (Nat.choose_le_pow k 2) d
        _ = k ^ (2 * d) := by rw [← pow_mul]
    calc (∑ i ∈ Finset.range (d + 1), n.choose i * (k.choose 2) ^ i)
        ≤ ∑ i ∈ Finset.range (d + 1), n.choose i * k ^ (2 * d) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range (d + 1), n.choose i) * k ^ (2 * d) :=
          (Finset.sum_mul _ _ _).symm

/-- Tails of a finite hypothesis class over `Fin (n + 1)`, as a class over `Fin n`. -/
private def tailsClass {n k : ℕ} (H : Finset (Fin (n + 1) → Fin k)) :
    Finset (Fin n → Fin k) :=
  H.image Fin.tail

/-- A tail extends with every label of `p` when each label appears as a head value. -/
private abbrev branchPred {n k : ℕ} (H : Finset (Fin (n + 1) → Fin k))
    (p : Finset (Fin k)) (t : Fin n → Fin k) : Prop :=
  ∀ a ∈ p, ∃ h ∈ H, Fin.tail h = t ∧ h 0 = a

/-- Tails extending with every label of `p`. -/
private def branchClass {n k : ℕ} (H : Finset (Fin (n + 1) → Fin k))
    (p : Finset (Fin k)) : Finset (Fin n → Fin k) :=
  (tailsClass H).filter (branchPred H p)

/-- Head values appearing among the extensions of a tail. -/
private def extLabels {n k : ℕ} (H : Finset (Fin (n + 1) → Fin k))
    (t : Fin n → Fin k) : Finset (Fin k) :=
  (H.filter fun h => Fin.tail h = t).image fun h => h 0

/-- Unordered label pairs, indexing the branch classes. -/
private def labelPairs (k : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.powersetCard 2

/-- There are `k.choose 2` unordered label pairs. -/
private theorem card_labelPairs (k : ℕ) : (labelPairs k).card = k.choose 2 := by
  simp only [labelPairs, Finset.card_powersetCard, Finset.card_fin]

/-- Two hypotheses with the same tail and head agree everywhere. -/
private theorem cons_eq_of_tail_head {n k : ℕ} {h₁ h₂ : Fin (n + 1) → Fin k}
    (ht : Fin.tail h₁ = Fin.tail h₂) (h0 : h₁ 0 = h₂ 0) : h₁ = h₂ := by
  have c1 : (Fin.cons (h₁ 0) (Fin.tail h₁) : Fin (n + 1) → Fin k) = h₁ :=
    Fin.cons_self_tail _
  have c2 : (Fin.cons (h₂ 0) (Fin.tail h₂) : Fin (n + 1) → Fin k) = h₂ :=
    Fin.cons_self_tail _
  rw [← c1, ← c2, h0, ht]

/-- Tails inherit the dimension bound, lifting shattering along `Fin.succ`. -/
private theorem tailsDim {n k d : ℕ} {H : Finset (Fin (n + 1) → Fin k)}
    (hd : NDimLE (↑H : ConceptClass (Fin (n + 1)) (Fin k)) d) :
    NDimLE (↑(tailsClass H) : ConceptClass (Fin n) (Fin k)) d := by
  by_cases hk : k = 0
  · subst hk
    intro s hs hsh
    obtain ⟨f₀, _, _, _⟩ := hsh
    have hpos : 0 < s.card := by omega
    obtain ⟨x, _⟩ := Finset.card_pos.mp hpos
    exact (f₀ x).elim0
  · have hm : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m, rfl⟩ := hm
    intro s hs hsh
    obtain ⟨f₀, f₁, hne, hwit⟩ := hsh
    have hcard : (s.map (Fin.succEmb n)).card = d + 1 := by
      rw [Finset.card_map, hs]
    apply hd _ hcard
    refine ⟨(Fin.cons (0 : Fin (m + 1)) f₀ : Fin (n + 1) → Fin (m + 1)),
      (Fin.cons (0 : Fin (m + 1)) f₁ : Fin (n + 1) → Fin (m + 1)), ?_, ?_⟩
    · intro j hj
      rw [Finset.mem_map] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      simpa using hne i hi
    · intro u hu
      obtain ⟨w, hw, hw1, hw0⟩ := hwit (s.filter fun i => (Fin.succEmb n) i ∈ u)
        (fun y hy => (Finset.mem_filter.mp hy).1)
      rw [Finset.mem_coe] at hw
      simp only [tailsClass, Finset.mem_image] at hw
      obtain ⟨h, mh, htail⟩ := hw
      refine ⟨h, Finset.mem_coe.mpr mh, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
      · have hjm := hu hj
        rw [Finset.mem_map] at hjm
        obtain ⟨i, hi, rfl⟩ := hjm
        have hiv : i ∈ s.filter (fun i => (Fin.succEmb n) i ∈ u) := by
          rw [Finset.mem_filter]
          exact ⟨hi, hj⟩
        have e1 : h (⇑(Fin.succEmb n) i) = w i := by
          rw [Fin.coe_succEmb, ← htail]
          rfl
        rw [e1]
        have hw1i := hw1 i hiv
        rw [hw1i, Fin.coe_succEmb, Fin.cons_succ]
      · rw [Finset.mem_map] at hj1
        obtain ⟨i, hi, rfl⟩ := hj1
        have hiv : i ∉ s.filter (fun i => (Fin.succEmb n) i ∈ u) := by
          rw [Finset.mem_filter]
          exact fun h => hj2 h.2
        have e1 : h (⇑(Fin.succEmb n) i) = w i := by
          rw [Fin.coe_succEmb, ← htail]
          rfl
        rw [e1]
        have hw0i := hw0 i hi hiv
        rw [hw0i, Fin.coe_succEmb, Fin.cons_succ]

/-- A branch class over a label pair has dimension at most one less: shattering
lifts by adding the split point. -/
private theorem branchDim {n k d : ℕ} {H : Finset (Fin (n + 1) → Fin k)}
    (hd : NDimLE (↑H : ConceptClass (Fin (n + 1)) (Fin k)) (d + 1))
    {p : Finset (Fin k)} (hp2 : p.card = 2) :
    NDimLE (↑(branchClass H p) : ConceptClass (Fin n) (Fin k)) d := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp2
  intro s hs hsh
  obtain ⟨f₀, f₁, hne, hwit⟩ := hsh
  have h0mod : (0 : Fin (n + 1)) ∉ s.map (Fin.succEmb n) := by
    rw [Finset.mem_map]
    rintro ⟨i, _, hcon⟩
    rw [Fin.coe_succEmb] at hcon
    exact Fin.succ_ne_zero i hcon
  have hcard : (insert (0 : Fin (n + 1)) (s.map (Fin.succEmb n))).card =
      d + 1 + 1 := by
    rw [Finset.card_insert_of_notMem h0mod, Finset.card_map, hs]
  apply hd _ hcard
  refine ⟨(Fin.cons a f₀ : Fin (n + 1) → Fin k),
    (Fin.cons b f₁ : Fin (n + 1) → Fin k), ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_insert] at hj
    obtain rfl | hj := hj
    · simpa using hab
    · rw [Finset.mem_map] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      simpa using hne i hi
  · intro u hu
    obtain ⟨w, hw, hw1, hw0⟩ := hwit (s.filter fun i => (Fin.succEmb n) i ∈ u)
      (fun y hy => (Finset.mem_filter.mp hy).1)
    rw [Finset.mem_coe] at hw
    simp only [branchClass, tailsClass, Finset.mem_filter, Finset.mem_image,
      branchPred] at hw
    obtain ⟨⟨_, _, _⟩, hboth⟩ := hw
    have hma : a ∈ ({a, b} : Finset (Fin k)) := by simp
    have hmb : b ∈ ({a, b} : Finset (Fin k)) := by simp
    obtain ⟨ha_h, mha, htail_a, h0_a⟩ := hboth a hma
    obtain ⟨hb_h, mhb, htail_b, h0_b⟩ := hboth b hmb
    by_cases h0u : (0 : Fin (n + 1)) ∈ u
    · refine ⟨hb_h, Finset.mem_coe.mpr mhb, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
      · have hjm := hu hj
        rw [Finset.mem_insert] at hjm
        obtain rfl | hjm := hjm
        · rw [h0_b, Fin.cons_zero]
        · rw [Finset.mem_map] at hjm
          obtain ⟨i, hi, rfl⟩ := hjm
          have hiv : i ∈ s.filter (fun i => (Fin.succEmb n) i ∈ u) := by
            rw [Finset.mem_filter]
            exact ⟨hi, hj⟩
          have e1 : hb_h (⇑(Fin.succEmb n) i) = w i := by
            rw [Fin.coe_succEmb, ← htail_b]
            rfl
          rw [e1]
          have hw1i := hw1 i hiv
          rw [hw1i, Fin.coe_succEmb, Fin.cons_succ]
      · rw [Finset.mem_insert] at hj1
        obtain rfl | hj1 := hj1
        · exact absurd h0u hj2
        · rw [Finset.mem_map] at hj1
          obtain ⟨i, hi, rfl⟩ := hj1
          have hiv : i ∉ s.filter (fun i => (Fin.succEmb n) i ∈ u) := by
            rw [Finset.mem_filter]
            exact fun h => hj2 h.2
          have e1 : hb_h (⇑(Fin.succEmb n) i) = w i := by
            rw [Fin.coe_succEmb, ← htail_b]
            rfl
          rw [e1]
          have hw0i := hw0 i hi hiv
          rw [hw0i, Fin.coe_succEmb, Fin.cons_succ]
    · refine ⟨ha_h, Finset.mem_coe.mpr mha, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
      · have hjm := hu hj
        rw [Finset.mem_insert] at hjm
        obtain rfl | hjm := hjm
        · exact absurd hj h0u
        · rw [Finset.mem_map] at hjm
          obtain ⟨i, hi, rfl⟩ := hjm
          have hiv : i ∈ s.filter (fun i => (Fin.succEmb n) i ∈ u) := by
            rw [Finset.mem_filter]
            exact ⟨hi, hj⟩
          have e1 : ha_h (⇑(Fin.succEmb n) i) = w i := by
            rw [Fin.coe_succEmb, ← htail_a]
            rfl
          rw [e1]
          have hw1i := hw1 i hiv
          rw [hw1i, Fin.coe_succEmb, Fin.cons_succ]
      · rw [Finset.mem_insert] at hj1
        obtain rfl | hj1 := hj1
        · rw [h0_a, Fin.cons_zero]
        · rw [Finset.mem_map] at hj1
          obtain ⟨i, hi, rfl⟩ := hj1
          have hiv : i ∉ s.filter (fun i => (Fin.succEmb n) i ∈ u) := by
            rw [Finset.mem_filter]
            exact fun h => hj2 h.2
          have e1 : ha_h (⇑(Fin.succEmb n) i) = w i := by
            rw [Fin.coe_succEmb, ← htail_a]
            rfl
          rw [e1]
          have hw0i := hw0 i hi hiv
          rw [hw0i, Fin.coe_succEmb, Fin.cons_succ]

/-- The fiber over a tail has as many elements as there are extending labels. -/
private theorem fiber_card_eq {n k : ℕ} (H : Finset (Fin (n + 1) → Fin k))
    (t : Fin n → Fin k) :
    (H.filter fun h => Fin.tail h = t).card = (extLabels H t).card := by
  have hInj : Set.InjOn (fun h : Fin (n + 1) → Fin k => h 0)
      ↑(H.filter fun h => Fin.tail h = t) := by
    intro h1 mh1 h2 mh2 heq
    have heq0 : h1 0 = h2 0 := heq
    rw [Finset.mem_coe, Finset.mem_filter] at mh1 mh2
    have ht : Fin.tail h1 = Fin.tail h2 := by rw [mh1.2, mh2.2]
    exact cons_eq_of_tail_head ht heq0
  simp only [extLabels]
  exact (Finset.card_image_of_injOn hInj).symm

/-- Pairs of extending labels are the branch indices containing a tail. -/
private theorem pairs_card_eq {n k : ℕ} (H : Finset (Fin (n + 1) → Fin k))
    (t : Fin n → Fin k) :
    (extLabels H t).card.choose 2 =
      ((labelPairs k).filter fun p => branchPred H p t).card := by
  have hPQ : (labelPairs k).filter (fun p => branchPred H p t) =
      (extLabels H t).powersetCard 2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_powersetCard, labelPairs, branchPred]
    constructor
    · rintro ⟨⟨_, hcard⟩, hQ⟩
      refine ⟨?_, hcard⟩
      intro a ha
      obtain ⟨h, mh, htail, h0⟩ := hQ a ha
      simp only [extLabels, Finset.mem_image]
      exact ⟨h, Finset.mem_filter.mpr ⟨mh, htail⟩, h0⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨Finset.subset_univ _, hcard⟩, ?_⟩
      intro a ha
      have hsuba := hsub ha
      simp only [extLabels, Finset.mem_image, Finset.mem_filter] at hsuba
      obtain ⟨h, ⟨mh, htail⟩, h0⟩ := hsuba
      exact ⟨h, mh, htail, h0⟩
  rw [hPQ, Finset.card_powersetCard]

/-- Splitting the count into unique tails and branch contributions. -/
private theorem countSplit {n k : ℕ} (H : Finset (Fin (n + 1) → Fin k)) :
    H.card ≤ (tailsClass H).card +
      ∑ p ∈ labelPairs k, (branchClass H p).card := by
  have hfib : H.card =
      ∑ t ∈ tailsClass H, (H.filter fun h => Fin.tail h = t).card := by
    have hmaps : Set.MapsTo (fun h : Fin (n + 1) → Fin k => Fin.tail h)
        (↑H : Set _) ↑(tailsClass H) := by
      intro h mh
      rw [Finset.mem_coe] at mh ⊢
      simp only [tailsClass, Finset.mem_image]
      exact ⟨h, mh, rfl⟩
    have h := Finset.card_eq_sum_card_fiberwise (s := H)
      (t := tailsClass H) hmaps
    simpa using h
  have hle : ∀ t ∈ tailsClass H, (H.filter fun h => Fin.tail h = t).card ≤
      1 + ((labelPairs k).filter fun p => branchPred H p t).card := by
    intro t _
    rw [fiber_card_eq H t, ← pairs_card_eq H t]
    exact le_one_add_choose_two _
  have hsplit : (∑ t ∈ tailsClass H,
      (1 + ((labelPairs k).filter fun p => branchPred H p t).card)) =
      (tailsClass H).card + ∑ t ∈ tailsClass H,
        ((labelPairs k).filter fun p => branchPred H p t).card := by
    rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones]
  have hswap : (∑ t ∈ tailsClass H,
      ((labelPairs k).filter fun p => branchPred H p t).card) =
      ∑ p ∈ labelPairs k, (branchClass H p).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, branchClass]
    rw [Finset.sum_comm]
  rw [hfib]
  calc ∑ t ∈ tailsClass H, (H.filter fun h => Fin.tail h = t).card
      ≤ ∑ t ∈ tailsClass H,
        (1 + ((labelPairs k).filter fun p => branchPred H p t).card) :=
        Finset.sum_le_sum hle
    _ = (tailsClass H).card + ∑ t ∈ tailsClass H,
          ((labelPairs k).filter fun p => branchPred H p t).card := hsplit
    _ = (tailsClass H).card + ∑ p ∈ labelPairs k, (branchClass H p).card := by
        rw [hswap]

/-- Finite-class core: the class size is at most the binomial sum. -/
private theorem card_le_boundSum {k : ℕ} : ∀ (n d : ℕ)
    (H : Finset (Fin n → Fin k)),
    NDimLE (↑H : ConceptClass (Fin n) (Fin k)) d → H.card ≤ boundSum n d k := by
  intro n
  induction n with
  | zero =>
    intro d H hd
    have h1 : H.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro h1 _ h2 _
      funext i
      exact i.elim0
    have hB : boundSum 0 d k = 1 := by
      simp only [boundSum]
      exact boundSum_zero_left d (k.choose 2)
    rw [hB]
    exact h1
  | succ n IH =>
    intro d H hd
    cases d with
    | zero =>
      have h1 : H.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro h1 m1 h2 m2
        funext x
        exact nDimLE_zero _ hd _ _ (Finset.mem_coe.mpr m1)
          (Finset.mem_coe.mpr m2) x
      have hB : boundSum (n + 1) 0 k = 1 := by
        simp only [boundSum]
        exact boundSum_zero_right (n + 1) (k.choose 2)
      rw [hB]
      exact h1
    | succ d =>
      by_cases hk0 : k = 0
      · subst hk0
        have hHe : H = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro h _
          exact (h 0).elim0
        rw [hHe, Finset.card_empty]
        exact Nat.zero_le _
      · have hT : NDimLE (↑(tailsClass H) : ConceptClass (Fin n) (Fin k))
            (d + 1) :=
          tailsDim hd
        have hB : ∀ p ∈ labelPairs k,
            NDimLE (↑(branchClass H p) : ConceptClass (Fin n) (Fin k)) d := by
          intro p hp
          have hp2 : p.card = 2 := by
            have hm : p ∈ Finset.univ.powersetCard 2 := hp
            exact (Finset.mem_powersetCard.mp hm).2
          exact branchDim hd hp2
        have IH1 : (tailsClass H).card ≤ boundSum n (d + 1) k :=
          IH _ _ hT
        have IH2 : ∀ p ∈ labelPairs k,
            (branchClass H p).card ≤ boundSum n d k := by
          intro p hp
          exact IH _ _ (hB p hp)
        have hsum : ∑ p ∈ labelPairs k, (branchClass H p).card ≤
            (k.choose 2) * boundSum n d k := by
          have h := Finset.sum_le_card_nsmul (labelPairs k) _ _
            (fun p hp => IH2 p hp)
          rw [nsmul_eq_mul, card_labelPairs] at h
          exact h
        have hcount := countSplit H
        have hP : boundSum (n + 1) (d + 1) k =
            boundSum n (d + 1) k + (k.choose 2) * boundSum n d k := by
          simp only [boundSum]
          exact pascal_sum n d (k.choose 2)
        calc H.card ≤ (tailsClass H).card +
                ∑ p ∈ labelPairs k, (branchClass H p).card := hcount
          _ ≤ boundSum n (d + 1) k + (k.choose 2) * boundSum n d k :=
              add_le_add IH1 hsum
          _ = boundSum (n + 1) (d + 1) k := hP.symm

/-- The evaluation-vector count is at most the binomial sum. -/
private theorem card_realized_le {α β : Type*} [Fintype β]
    (C : ConceptClass α β) (d : ℕ) (hd : NDimLE C d)
    (n : ℕ) (x : Fin n → α) :
    (((fun c : α → β => fun i : Fin n => c (x i)) '' C).ncard) ≤
      boundSum n d (Fintype.card β) := by
  classical
  set e : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  set R_set : Set (Fin n → β) :=
    (fun c : α → β => fun i : Fin n => c (x i)) '' C with hR
  set F : Finset (Fin n → β) := R_set.toFinset with hF
  set e' : (Fin n → β) → (Fin n → Fin (Fintype.card β)) :=
    fun v i => e (v i) with he'
  set W : Finset (Fin n → Fin (Fintype.card β)) := F.image e' with hW
  have wWit : ∀ w ∈ W, ∃ c ∈ C, ∀ i, w i = e (c (x i)) := by
    intro w hw
    simp only [hW, Finset.mem_image, hF, Set.mem_toFinset, hR,
      Set.mem_image] at hw
    obtain ⟨v, ⟨c, mc, rfl⟩, rfl⟩ := hw
    refine ⟨c, mc, fun i => ?_⟩
    simp only [he']
  have he'inj : Function.Injective e' := by
    intro v1 v2 h
    funext i
    have hi := congrFun h i
    simp only [he'] at hi
    exact e.injective hi
  have hWdim : NDimLE (↑W : ConceptClass (Fin n) (Fin (Fintype.card β))) d := by
    intro s hs hsh
    obtain ⟨f₀, f₁, hne, hwit⟩ := hsh
    have hinj : ∀ i ∈ s, ∀ j ∈ s, x i = x j → i = j := by
      intro i hi j hj hxij
      by_cases hij : i = j
      · exact hij
      · exfalso
        have h1 : ({i} : Finset (Fin n)) ⊆ s := by
          intro y hy
          rw [Finset.mem_singleton.mp hy]
          exact hi
        have h2 : ({i, j} : Finset (Fin n)) ⊆ s := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          obtain rfl | rfl := hy
          · exact hi
          · exact hj
        obtain ⟨w₁, mw₁, hw1₁, hw1₀⟩ := hwit {i} h1
        obtain ⟨w₂, mw₂, hw2₁, hw2₀⟩ := hwit {i, j} h2
        obtain ⟨c₁, mc₁, hc₁⟩ := wWit w₁ (Finset.mem_coe.mp mw₁)
        obtain ⟨c₂, mc₂, hc₂⟩ := wWit w₂ (Finset.mem_coe.mp mw₂)
        have hji : j ∉ ({i} : Finset (Fin n)) :=
          fun h => hij (Finset.mem_singleton.mp h).symm
        have e1 : w₁ i = f₁ i := hw1₁ i (by simp)
        have e2 : w₁ j = f₀ j := hw1₀ j hj hji
        have e3 : w₂ i = f₁ i := hw2₁ i (by simp)
        have e4 : w₂ j = f₁ j := hw2₁ j (by simp)
        have g1 : e (c₁ (x i)) = e (c₁ (x j)) := by rw [hxij]
        rw [← hc₁ i, ← hc₁ j] at g1
        have g2 : e (c₂ (x i)) = e (c₂ (x j)) := by rw [hxij]
        rw [← hc₂ i, ← hc₂ j] at g2
        rw [e1, e2] at g1
        rw [e3, e4] at g2
        exact hne j hj (g1.symm.trans g2)
    have hInjOn : Set.InjOn x ↑s := by
      intro a ha b hb hab
      rw [Finset.mem_coe] at ha hb
      exact hinj a ha b hb hab
    have himg : (s.image x).card = d + 1 := by
      rw [Finset.card_image_of_injOn hInjOn, hs]
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, _⟩ := hsne
    set g : α → Fin n :=
      fun a => if h : ∃ i, i ∈ s ∧ x i = a then Classical.choose h else i₀ with hg
    have hgval : ∀ (i : Fin n), i ∈ s → g (x i) = i := by
      intro i hi
      have hex : ∃ i', i' ∈ s ∧ x i' = x i := ⟨i, hi, rfl⟩
      have hspec := Classical.choose_spec hex
      have hch : Classical.choose hex = i := hinj _ hspec.1 _ hi hspec.2
      simp only [hg]
      rw [dite_eq_left hex]
      exact hch
    set F₀ : α → β := fun a => e.symm (f₀ (g a)) with hF₀
    set F₁ : α → β := fun a => e.symm (f₁ (g a)) with hF₁
    apply hd _ himg
    refine ⟨F₀, F₁, ?_, ?_⟩
    · intro a ha
      simp only [hF₀, hF₁]
      rw [Finset.mem_image] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      rw [hgval i hi]
      exact fun hcon => hne i hi (e.symm.injective hcon)
    · intro u hu
      obtain ⟨w, hw, hw1, hw0⟩ := hwit (s.filter fun i => x i ∈ u)
        (fun y hy => (Finset.mem_filter.mp hy).1)
      obtain ⟨c, mc, hc⟩ := wWit w (Finset.mem_coe.mp hw)
      refine ⟨c, mc, fun a ha => ?_, fun a ha1 ha2 => ?_⟩
      · have hau := hu ha
        rw [Finset.mem_image] at hau
        obtain ⟨i, hi, rfl⟩ := hau
        simp only [hF₁]
        have hiv : i ∈ s.filter (fun i => x i ∈ u) := by
          rw [Finset.mem_filter]
          exact ⟨hi, ha⟩
        have hw1i := hw1 i hiv
        have hce : c (x i) = e.symm (w i) := by
          have h := congrArg e.symm (hc i)
          rw [e.symm_apply_apply] at h
          exact h.symm
        rw [hce, hw1i, hgval i hi]
      · rw [Finset.mem_image] at ha1
        obtain ⟨i, hi, rfl⟩ := ha1
        simp only [hF₀]
        have hiv : i ∉ s.filter (fun i => x i ∈ u) := by
          rw [Finset.mem_filter]
          exact fun h => ha2 h.2
        have hw0i := hw0 i hi hiv
        have hce : c (x i) = e.symm (w i) := by
          have h := congrArg e.symm (hc i)
          rw [e.symm_apply_apply] at h
          exact h.symm
        rw [hce, hw0i, hgval i hi]
  have hWF : W.card = F.card := by
    rw [hW]
    exact Finset.card_image_of_injective _ he'inj
  have hFncard : F.card = R_set.ncard := by
    rw [hF]
    exact (Set.ncard_eq_toFinset_card' _).symm
  rw [← hFncard, ← hWF]
  exact card_le_boundSum n d W hWdim

/-- **Natarajan's lemma.** A concept class of Natarajan dimension at most `d`,
over a finite label type of cardinality `k`, realizes at most
`∑ i ∈ Finset.range (d + 1), n.choose i * (k.choose 2) ^ i` distinct
evaluation vectors on `n` sample points. The domain and class may be infinite,
and sample points may repeat. Taking `α = Fin n` and `x = id` gives the bound
for any set of labelings of `n` points.

For `1 ≤ k`, the sum is at most
`(∑ i ∈ Finset.range (d + 1), n.choose i) * k ^ (2 * d)`,
which is at most `(n + 1) ^ d * k ^ (2 * d)`. For `k = 2`, the sum
is the Sauer–Shelah sum. Empty samples, empty classes and `d = 0` are allowed.

Sources: B. K. Natarajan, "On Learning Sets and Functions",
*Machine Learning* 4 (1989), 67–97; S. Shalev-Shwartz and S. Ben-David,
*Understanding Machine Learning: From Theory to Algorithms*,
Cambridge University Press, 2014, Chapter 29. -/
public theorem natarajan_lemma_sum {α β : Type*} [Fintype β]
    (C : ConceptClass α β) (d : ℕ) (hd : NDimLE C d)
    (n : ℕ) (x : Fin n → α) :
    let k := Fintype.card β
    let r := ((fun c : α → β => fun i : Fin n => c (x i)) '' C).ncard
    let B := ∑ i ∈ Finset.range (d + 1), n.choose i * (k.choose 2) ^ i
    let S := ∑ i ∈ Finset.range (d + 1), n.choose i
    r ≤ B ∧
      (1 ≤ k → B ≤ S * k ^ (2 * d) ∧
        S * k ^ (2 * d) ≤ (n + 1) ^ d * k ^ (2 * d)) ∧
      (k = 2 → B = S ∧ r ≤ S)
    := by
  have h1 := card_realized_le C d hd n x
  have h2 : 1 ≤ Fintype.card β →
      boundSum n d (Fintype.card β) ≤
        sauerSum n d * (Fintype.card β) ^ (2 * d) ∧
      sauerSum n d * (Fintype.card β) ^ (2 * d) ≤
        (n + 1) ^ d * (Fintype.card β) ^ (2 * d) := by
    intro hk
    have hB := boundSum_le_sauerMul (Fintype.card β) d n hk
    have hS := sauerSum_le n d
    refine ⟨?_, ?_⟩
    · simpa [boundSum, sauerSum] using hB
    · have hmul : (∑ i ∈ Finset.range (d + 1), n.choose i) *
          (Fintype.card β) ^ (2 * d) ≤
          (n + 1) ^ d * (Fintype.card β) ^ (2 * d) :=
        Nat.mul_le_mul hS le_rfl
      simpa [sauerSum] using hmul
  have h3 : Fintype.card β = 2 →
      boundSum n d (Fintype.card β) = sauerSum n d ∧
      (((fun c : α → β => fun i : Fin n => c (x i)) '' C).ncard) ≤
        sauerSum n d := by
    intro hk2
    have hc : (Fintype.card β).choose 2 = 1 := by
      rw [hk2]
      exact Nat.choose_self 2
    have hBS : boundSum n d (Fintype.card β) = sauerSum n d := by
      simp only [boundSum, sauerSum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hc, one_pow, mul_one]
    refine ⟨hBS, ?_⟩
    rw [← hBS]
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · exact h1
  · exact h2
  · exact h3

end Cslib.MachineLearning.PACLearning
