/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
import Batteries.Data.ByteArray

/-!
# Sieve of Eratosthenes

This unpruned sieve uses a byte array. For each integer `p` from `2` through
`n`, including composite `p`, it marks the multiples `2p, 3p, …` up to `n`.
The output agrees with the classical sieve: the nonzero entries are exactly
the indices of primes at most `n`. Counting them computes the prime-counting
function.

This is a plain Lean implementation with functional correctness proofs.
Time and space complexity are outside the scope of this development.

The implementation and correctness proof are adapted from the repository's
formalization of Pierre Dusart, *Explicit estimates of some functions over
primes* (2018), Ramanujan J. 45, 227–251, DOI 10.1007/s11139-016-9839-4.
-/

public section

namespace Cslib.Algorithms.Lean.EratosthenesSieve

private def initArr (n : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := n + 1) (fun i => if i.val < 2 then (0 : UInt8) else 1))

private def markMultiples (arr : ByteArray) (p k : Nat) : Nat → ByteArray
  | 0 => arr
  | fuel + 1 =>
    if h : k < arr.size then markMultiples (arr.set k 0 h) p (k + p) fuel
    else arr

private def sieveLoop (arr : ByteArray) (p : Nat) : Nat → ByteArray
  | 0 => arr
  | fuel + 1 =>
    if _ : p < arr.size then
      sieveLoop (markMultiples arr p (2 * p) (arr.size + 1)) (p + 1) fuel
    else arr

/-- Sieve the integers from `0` through `n` inclusive. A zero byte marks a nonprime. -/
def sieveArr (n : Nat) : ByteArray :=
  sieveLoop (initArr n) 2 (n + 1)

/-- Count the primes less than or equal to `n` by sieving. -/
def sieveCount (n : Nat) : Nat :=
  List.countP (fun i => decide ((sieveArr n).get! i ≠ 0)) (List.range (n + 1))

private theorem size_markMultiples (arr : ByteArray) (p k fuel : Nat) :
    (markMultiples arr p k fuel).size = arr.size := by
  induction fuel generalizing arr k with
  | zero => rfl
  | succ fuel ih =>
    by_cases hk : k < arr.size
    · simp only [markMultiples, dite_eq_left hk, ih]
      exact ByteArray.size_set arr ⟨k, hk⟩ 0
    · simp only [markMultiples, dite_eq_right hk]

-- With enough fuel, the loop clears exactly the indices in the progression starting at k.
private theorem get!_markMultiples (arr : ByteArray) (p k fuel : Nat) (hp : 1 ≤ p)
    (hf : arr.size ≤ fuel + k) (i : Nat) (hi : i < arr.size) :
    (markMultiples arr p k fuel).get! i = 0 ↔
      (arr.get! i = 0 ∨ ∃ t, k + p * t = i) := by
  induction fuel generalizing arr k with
  | zero =>
    simp only [markMultiples]
    exact ⟨Or.inl, fun h => h.elim id (by rintro ⟨t, ht⟩; omega)⟩
  | succ fuel ih =>
    by_cases hk : k < arr.size
    · have hsize : (arr.set k 0 hk).size = arr.size := ByteArray.size_set arr ⟨k, hk⟩ 0
      have hi' : i < (arr.set k 0 hk).size := hsize.symm ▸ hi
      have hf' : (arr.set k 0 hk).size ≤ fuel + (k + p) := by omega
      have cell : (arr.set k 0 hk).get! i = 0 ↔ (arr.get! i = 0 ∨ k = i) := by
        change (arr.data.set k 0 hk)[i]! = 0 ↔ (arr.data[i]! = 0 ∨ k = i)
        rw [getElem!_pos _ i (by simpa only [Array.size_set, ByteArray.size_data] using hi),
          getElem!_pos arr.data i hi, Array.getElem_set]
        by_cases h : k = i <;> simp [h]
      rw [markMultiples, dite_eq_left hk, ih _ _ hf' hi', cell]
      constructor
      · rintro ((h | rfl) | ⟨t, ht⟩)
        · exact Or.inl h
        · exact Or.inr ⟨0, by simp⟩
        · exact Or.inr ⟨t + 1, by rw [Nat.mul_succ]; omega⟩
      · rintro (h | ⟨t, ht⟩)
        · exact Or.inl (Or.inl h)
        · cases t with
          | zero => exact Or.inl (Or.inr (by simpa using ht))
          | succ t =>
            rw [Nat.mul_succ] at ht
            exact Or.inr ⟨t, by omega⟩
    · simp only [markMultiples, dite_eq_right hk]
      exact ⟨Or.inl, fun h => h.elim id (by rintro ⟨t, ht⟩; omega)⟩

private theorem size_sieveLoop (arr : ByteArray) (p fuel : Nat) :
    (sieveLoop arr p fuel).size = arr.size := by
  induction fuel generalizing arr p with
  | zero => rfl
  | succ fuel ih =>
    by_cases hp : p < arr.size
    · simp only [sieveLoop, dite_eq_left hp, ih, size_markMultiples]
    · simp only [sieveLoop, dite_eq_right hp]

-- At step p, the array reflects all proper divisors from 2 through p - 1.
private theorem get!_sieveLoop (arr : ByteArray) (p fuel : Nat)
    (h2 : 2 ≤ p) (hf : arr.size ≤ fuel + p)
    (hbase : ∀ j < arr.size, arr.get! j = 0 ↔
      (j < 2 ∨ ∃ q, q ∣ j ∧ 2 ≤ q ∧ q < p ∧ q < j))
    (i : Nat) (hi : i < arr.size) :
    (sieveLoop arr p fuel).get! i = 0 ↔ (i < 2 ∨ ∃ q, q ∣ i ∧ 2 ≤ q ∧ q < i) := by
  induction fuel generalizing arr p with
  | zero =>
    rw [sieveLoop, hbase i hi]
    exact or_congr Iff.rfl (exists_congr fun q => by
      constructor <;> rintro ⟨hd, hq₂, hq⟩ <;> exact ⟨hd, hq₂, by omega⟩)
  | succ fuel ih =>
    by_cases hp : p < arr.size
    · let marked := markMultiples arr p (2 * p) (arr.size + 1)
      have hs : marked.size = arr.size := size_markMultiples _ _ _ _
      have hmarked (j : Nat) (hj : j < marked.size) : marked.get! j = 0 ↔
          (j < 2 ∨ ∃ q, q ∣ j ∧ 2 ≤ q ∧ q < p + 1 ∧ q < j) := by
        have hj' : j < arr.size := hs ▸ hj
        rw [get!_markMultiples arr p (2 * p) (arr.size + 1) (by omega) (by omega) j hj', hbase j hj']
        constructor
        · rintro ((h | ⟨q, hd, hq₂, hqp, hqj⟩) | ⟨t, ht⟩)
          · exact Or.inl h
          · exact Or.inr ⟨q, hd, hq₂, by omega, hqj⟩
          · refine Or.inr ⟨p, ⟨2 + t, ?_⟩, h2, by omega, by omega⟩
            rw [Nat.mul_add, Nat.mul_comm p 2, ht]
        · rintro (h | ⟨q, hd, hq₂, hqp, hqj⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hlt : q < p
            · exact Or.inl (Or.inr ⟨q, hd, hq₂, hlt, hqj⟩)
            · have heq : q = p := by omega
              subst q
              obtain ⟨k, rfl⟩ := hd
              have hk : 1 < k := Nat.lt_of_mul_lt_mul_left (a := p) (by simpa only [Nat.mul_one] using hqj)
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
              exact Or.inr ⟨t, by rw [Nat.mul_add, Nat.mul_comm p 2]⟩
      rw [sieveLoop, dite_eq_left hp]
      exact ih marked (p + 1) (by omega) (by omega) hmarked (hs.symm ▸ hi)
    · rw [sieveLoop, dite_eq_right hp, hbase i hi]
      exact or_congr Iff.rfl (exists_congr fun q => by
        constructor <;> rintro ⟨hd, hq₂, hq⟩ <;> exact ⟨hd, hq₂, by omega⟩)

/-- The sieve has one byte for each integer from `0` through `n`. -/
@[simp]
theorem size_sieveArr (n : Nat) : (sieveArr n).size = n + 1 := by
  rw [sieveArr, size_sieveLoop]
  exact Array.size_ofFn

/-- An index within the sieve's range is prime exactly when its byte is nonzero. -/
theorem get!_sieveArr_ne_zero_iff (n i : Nat) (hi : i ≤ n) :
    (sieveArr n).get! i ≠ 0 ↔ i.Prime := by
  have hbase (j : Nat) (hj : j < (initArr n).size) : (initArr n).get! j = 0 ↔
      (j < 2 ∨ ∃ q, q ∣ j ∧ 2 ≤ q ∧ q < 2 ∧ q < j) := by
    let bytes := Array.ofFn (n := n + 1) (fun k => if k.val < 2 then (0 : UInt8) else 1)
    change j < bytes.size at hj
    change bytes[j]! = 0 ↔ _
    rw [getElem!_pos bytes j hj, Array.getElem_ofFn]
    dsimp only [bytes]
    have hnone : ¬ ∃ q, q ∣ j ∧ 2 ≤ q ∧ q < 2 ∧ q < j := by
      rintro ⟨q, _, hq₂, hq, _⟩
      omega
    simp only [hnone, or_false]
    by_cases h : j < 2 <;> simp [h]
  have hs : (initArr n).size = n + 1 := Array.size_ofFn
  rw [ne_eq, sieveArr, get!_sieveLoop _ _ _ (by decide) (by omega) hbase i (by omega)]
  by_cases h : i < 2
  · have hnp : ¬ i.Prime := fun hp => (Nat.not_lt_of_ge hp.two_le) h
    simp [h, hnp]
  · rw [or_iff_right h, ← Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ i), not_not]

/-- The sieve computes Mathlib's inclusive prime-counting function. -/
theorem sieveCount_eq_primeCounting (n : Nat) :
    sieveCount n = Nat.primeCounting n := by
  unfold sieveCount Nat.primeCounting Nat.primeCounting' Nat.count
  apply List.countP_congr
  intro i hi
  rw [List.mem_range] at hi
  rw [decide_eq_true_eq, decide_eq_true_eq]
  exact get!_sieveArr_ne_zero_iff n i (Nat.lt_succ_iff.mp hi)

end Cslib.Algorithms.Lean.EratosthenesSieve
