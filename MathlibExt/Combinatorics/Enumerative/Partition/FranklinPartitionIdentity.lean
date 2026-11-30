/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.PadicValNat

/-!
# Franklin's partition identity

For `1 ≤ k`, the number of partitions of `n` with exactly `m` distinct part sizes occurring at
least `k` times equals the number with exactly `m` distinct part sizes divisible by `k`.
For `k = 1` both statistics count all distinct part sizes. For `1 < k`, we use Franklin's
bijection in the direction from divisible sizes to repeated sizes. Each part divisible by `k`
is unbundled into `k` copies of its quotient. For every other part size `a`, the base-`k`
digits of its multiplicity give the remaining multiplicities at the sizes `k ^ j * a`.

## References

* Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal of Integer Sequences
  27 (2024), Article 24.6.5, Theorem 14 (Franklin), p. 7.
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Huang/huang9.html
* F. Franklin, *On partitions*, Johns Hopkins University Circulars 2 (1883), p. 72.
* Cristina Ballantine and Amanda Welch, *Beck-type companion identities for Franklin's identity*,
  Contributions to Discrete Mathematics 18 (2023), no. 1, pp. 53–65, Section 2.2.
  https://cdm.ucalgary.ca/article/view/72779
-/

namespace MetaMathlibExt

open Finset

/- The contribution of `c` copies of a single indivisible size `a`. -/
private def digitParts (k a c : ℕ) : Multiset ℕ :=
  ∑ j : Fin (Nat.digits k c).length, Multiset.replicate (Nat.digits k c)[j] (k ^ (j : ℕ) * a)

private theorem sum_digitParts (k a c : ℕ) : (digitParts k a c).sum = c * a := by
  unfold digitParts
  rw [← Multiset.coe_sumAddMonoidHom, map_sum]
  simp only [Multiset.coe_sumAddMonoidHom, Multiset.sum_replicate, nsmul_eq_mul, ← mul_assoc,
    ← Finset.sum_mul]
  congr 1
  simpa only [List.mapIdx_eq_ofFn, List.sum_ofFn, List.get_eq_getElem, Fin.getElem_fin,
    Nat.cast_id] using Nat.eq_mapIdx_digits_sum k c

private theorem count_digitParts {k a b j c : ℕ} (hk : 1 < k) (ha : ¬ k ∣ a) (hb : ¬ k ∣ b) :
    (digitParts k b c).count (k ^ j * a) = if b = a then (Nat.digits k c).getD j 0 else 0 := by
  have hk₀ : 0 < k := Nat.zero_lt_of_lt hk
  have ha₀ : a ≠ 0 := fun h => ha (h ▸ dvd_zero k)
  have hchain (i : ℕ) : k ^ i * b = k ^ j * a ↔ i = j ∧ b = a := by
    refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
    have hn := mul_ne_zero (pow_ne_zero j hk₀.ne') ha₀
    have h₁ := Nat.maxPowDvdDiv_of_pow_mul_eq hn h hb
    have h₂ := Nat.maxPowDvdDiv_of_pow_mul_eq (k := j) hn rfl ha
    exact Prod.mk.inj (h₁.symm.trans h₂)
  rw [digitParts, Multiset.count_sum']
  simp only [Multiset.count_replicate, hchain]
  by_cases h : b = a
  · simp only [h, and_true, ite_true]
    by_cases hj : j < (Nat.digits k c).length
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin (Nat.digits k c).length)]
      · simp [List.getD_eq_getElem?_getD, hj]
      · intro i _ hi
        rw [ite_eq_right (fun hij => hi (Fin.ext hij))]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [List.getD_eq_getElem?_getD, hj]
      · intro i _
        exact ite_eq_right (fun (hij : (i : ℕ) = j) => hj (hij ▸ i.isLt))
  · simp [h]

/- Unbundling the divisible parts contributes a multiple of `k` to each multiplicity;
expanding the indivisible parts contributes the remainder. -/
private def unbundledParts (k : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  ∑ a ∈ s.toFinset.filter (k ∣ ·), Multiset.replicate (k * s.count a) (a / k)

private def expandedParts (k : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  ∑ a ∈ s.toFinset.filter (¬ k ∣ ·), digitParts k a (s.count a)

private theorem count_unbundledParts {k : ℕ} (hk : 0 < k) (s : Multiset ℕ) (i : ℕ) :
    (unbundledParts k s).count i = k * s.count (k * i) := by
  rw [unbundledParts, Multiset.count_sum', Finset.sum_eq_single (k * i)]
  · simp [Nat.mul_div_cancel_left _ hk]
  · intro a ha hai
    have hd := (Finset.mem_filter.mp ha).2
    rw [Multiset.count_replicate, ite_eq_right]
    intro heq
    apply hai
    calc
      a = a / k * k := (Nat.div_mul_cancel hd).symm
      _ = k * i := by rw [heq, mul_comm]
  · intro ha
    have h : k * i ∉ s := fun hi => ha (by simp [hi])
    simp [Multiset.count_eq_zero_of_notMem h]

private theorem count_expandedParts {k a j : ℕ} (hk : 1 < k) (ha : ¬ k ∣ a) (s : Multiset ℕ) :
    (expandedParts k s).count (k ^ j * a) = s.count a / k ^ j % k := by
  rw [expandedParts, Multiset.count_sum', Finset.sum_eq_single a]
  · rw [count_digitParts hk ha ha, ite_eq_left rfl, Nat.getD_digits _ _ hk]
  · intro b hb hba
    rw [count_digitParts hk ha (mem_filter.mp hb).2, ite_eq_right hba]
  · intro ha'
    have h : a ∉ s := fun hi => ha' (by simp [hi, ha])
    simp [Multiset.count_eq_zero_of_notMem h, digitParts]

private def unbundle (k : ℕ) {n : ℕ} (p : n.Partition) : n.Partition := by
  apply Nat.Partition.ofSums n (unbundledParts k p.parts + expandedParts k p.parts)
  rw [Multiset.sum_add]
  unfold unbundledParts expandedParts
  rw [← Multiset.coe_sumAddMonoidHom, map_sum, map_sum]
  simp only [Multiset.coe_sumAddMonoidHom, sum_digitParts, Multiset.sum_replicate, nsmul_eq_mul]
  calc
    _ = (∑ a ∈ p.parts.toFinset.filter (k ∣ ·), p.parts.count a * a) +
        ∑ a ∈ p.parts.toFinset.filter (¬ k ∣ ·), p.parts.count a * a := by
          congr 1
          refine Finset.sum_congr rfl fun a ha => ?_
          simp only [Nat.cast_id]
          rw [mul_comm k, mul_assoc, mul_comm k, Nat.div_mul_cancel (mem_filter.mp ha).2]
    _ = n := by
      rw [sum_filter_add_sum_filter_not]
      simpa only [nsmul_eq_mul, Nat.cast_id, p.parts_sum] using
        (Finset.sum_multiset_count p.parts).symm

private theorem count_unbundle {k n a j : ℕ} (hk : 1 < k) (ha : ¬ k ∣ a) (p : n.Partition) :
    (unbundle k p).parts.count (k ^ j * a) =
      k * p.parts.count (k * (k ^ j * a)) + p.parts.count a / k ^ j % k := by
  have ha₀ : a ≠ 0 := fun h => ha (h ▸ dvd_zero k)
  rw [unbundle, Nat.Partition.count_ofSums_of_ne_zero _
    (mul_ne_zero (pow_ne_zero _ (Nat.zero_lt_of_lt hk).ne') ha₀), Multiset.count_add,
    count_unbundledParts (Nat.zero_lt_of_lt hk), count_expandedParts hk ha]

private theorem count_unbundle_div {k n i : ℕ} (hk : 1 < k) (hi : i ≠ 0) (p : n.Partition) :
    (unbundle k p).parts.count i / k = p.parts.count (k * i) := by
  have hd := Nat.not_dvd_divMaxPow hk hi
  nth_rw 1 [← Nat.pow_multiplicity_mul_divMaxPow k i]
  rw [count_unbundle hk hd, Nat.mul_add_div (Nat.zero_lt_of_lt hk),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.zero_lt_of_lt hk)), add_zero,
    Nat.pow_multiplicity_mul_divMaxPow]

/- Recover a number from all its digits, with zero digits beyond the end of its expansion. -/
private theorem eq_of_digits {k : ℕ} (hk : 1 < k) {c d : ℕ}
    (h : ∀ j : ℕ, c / k ^ j % k = d / k ^ j % k) : c = d := by
  induction c using Nat.strong_induction_on generalizing d with
  | ind c ih =>
    have h₀ : c % k = d % k := by simpa using h 0
    have htail : ∀ j : ℕ, c / k / k ^ j % k = d / k / k ^ j % k := by
      intro j
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using h (j + 1)
    by_cases hc : c = 0
    · subst c
      by_contra hd
      obtain ⟨j, hj⟩ : ∃ j, k ^ j ≤ d ∧ d < k ^ (j + 1) :=
        ⟨Nat.log k d, Nat.pow_log_le_self k (Ne.symm hd), Nat.lt_pow_succ_log_self hk d⟩
      have hdigit : 0 < d / k ^ j ∧ d / k ^ j < k := by
        exact ⟨Nat.div_pos hj.1 (pow_pos (Nat.zero_lt_of_lt hk) _),
          Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hj.2)⟩
      exact hdigit.1.ne' (by simpa [Nat.mod_eq_of_lt hdigit.2] using (h j).symm)
    · have hq := ih (c / k) (Nat.div_lt_self (Nat.pos_of_ne_zero hc) hk) htail
      rw [← Nat.mod_add_div c k, h₀, hq, Nat.mod_add_div]

private theorem unbundle_injective {k n : ℕ} (hk : 1 < k) :
    Function.Injective (unbundle k (n := n)) := by
  intro p q heq
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro a
  rcases em (k ∣ a) with ⟨i, rfl⟩ | ha
  · rcases eq_or_ne i 0 with rfl | hi
    · simp only [mul_zero]
      exact (Multiset.count_eq_zero_of_notMem (fun h => (p.parts_pos h).false)).trans
        (Multiset.count_eq_zero_of_notMem (fun h => (q.parts_pos h).false)).symm
    · rw [← count_unbundle_div hk hi p, ← count_unbundle_div hk hi q, heq]
  · apply eq_of_digits hk
    intro j
    have h := congrArg (fun r : n.Partition => r.parts.count (k ^ j * a) % k) heq
    simpa only [count_unbundle hk ha, Nat.mul_add_mod, Nat.mod_mod] using h

private theorem card_unbundle {k n : ℕ} (hk : 1 < k) (p : n.Partition) :
    ((unbundle k p).parts.toFinset.filter fun a => k ≤ (unbundle k p).parts.count a).card =
      (p.parts.toFinset.filter fun a => k ∣ a).card := by
  have hk₀ : 0 < k := Nat.zero_lt_of_lt hk
  have hmem (a : ℕ) (ha : a ≠ 0) :
      k ≤ (unbundle k p).parts.count a ↔ k * a ∈ p.parts := by
    rw [← Multiset.count_pos, ← count_unbundle_div hk ha, Nat.div_pos_iff, and_iff_right hk₀]
  refine Finset.card_bij (fun a _ => k * a) ?_ ?_ ?_
  · intro a ha
    have ha' : a ∈ (unbundle k p).parts := Multiset.mem_toFinset.mp (mem_filter.mp ha).1
    exact mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      ((hmem a ((unbundle k p).parts_pos ha').ne').mp (mem_filter.mp ha).2), dvd_mul_right k a⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hk₀ h
  · intro b hb
    obtain ⟨a, rfl⟩ := (mem_filter.mp hb).2
    have hm : k * a ∈ p.parts := Multiset.mem_toFinset.mp (mem_filter.mp hb).1
    have ha : a ≠ 0 := by rintro rfl; simpa using p.parts_pos hm
    have h := (hmem a ha).mpr hm
    exact ⟨a, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hk₀.trans_le h)),
      h⟩, rfl⟩

/-- **Franklin's partition identity.** Let $k \ge 1$ and let $m$ and $n$ be natural numbers. The
number of partitions of $n$ in which exactly $m$ distinct part sizes occur at least $k$ times
equals the number of partitions of $n$ in which exactly $m$ distinct part sizes are divisible by
$k$.

Source: Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal
of Integer Sequences 27 (2024), Article 24.6.5, Theorem 14 (Franklin)
(`jis-2024-24.6.5-thm-14`). -/
public theorem card_partition_franklin (k m n : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter fun p : n.Partition =>
        (p.parts.toFinset.filter fun a => k ≤ p.parts.count a).card = m).card
      = (Finset.univ.filter fun p : n.Partition =>
        (p.parts.toFinset.filter fun a => k ∣ a).card = m).card := by
  by_cases h : k = 1
  · subst k
    refine congrArg Finset.card (filter_congr fun p _ => ?_)
    have hp : p.parts.toFinset.filter (fun a => 1 ≤ p.parts.count a) = p.parts.toFinset := by
      exact filter_eq_self.mpr fun a ha => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
    simp [hp]
  · have hk' : 1 < k := lt_of_le_of_ne hk (Ne.symm h)
    have hinj : Function.Injective (unbundle k (n := n)) := unbundle_injective hk'
    have hsurj := Finite.surjective_of_injective hinj
    symm
    refine Finset.card_bij (fun p _ => unbundle k p) ?_ (fun _ _ _ _ h => hinj h) ?_
    · intro p hp
      simpa [card_unbundle hk' p] using hp
    · intro p hp
      obtain ⟨q, rfl⟩ := hsurj p
      exact ⟨q, by simpa [card_unbundle hk' q] using hp, rfl⟩

end MetaMathlibExt
