/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.CanonicalIntegerCollections

open MathlibExt.Combinatorics.Additive

namespace MathlibExtTest.Combinatorics.Additive.CanonicalIntegerCollections

-- Constructing from residue sets preserves the chosen representatives, not just their residues.
private theorem zeroThree_residues (n : ℤ) : ∃! d : ℤ, d ∈ ({0, 3} : Set ℤ) ∧ d ≡ n [ZMOD 2] := by
  have h (d : ℤ) : d ∈ ({0, 3} : Set ℤ) ∧ d ≡ n [ZMOD 2] ↔
      (d = 0 ∨ d = 3) ∧ d % 2 = n % 2 := Iff.rfl
  by_cases hn : n % 2 = 0
  · refine ⟨0, (h 0).mpr ⟨Or.inl rfl, by omega⟩, fun d hd => ?_⟩
    rcases (h d).mp hd with ⟨hmem, hmod⟩
    omega
  · refine ⟨3, (h 3).mpr ⟨Or.inr rfl, by omega⟩, fun d hd => ?_⟩
    rcases (h d).mp hd with ⟨hmem, hmod⟩
    omega

private noncomputable def zeroThree : CanonicalIntegerData :=
  CanonicalIntegerData.ofDigitSets (fun _ => 2) (fun _ => by decide)
    (fun _ => {0, 3}) (fun _ => Or.inl rfl) (fun _ => zeroThree_residues)

example (i : ℕ) : zeroThree.digitSet i = ({0, 3} : Set ℤ) :=
  CanonicalIntegerData.digitSet_ofDigitSets _ _ _ _ _ i

private def standard (b : ℕ → ℤ) (hb : ∀ i, 1 < b i) : CanonicalIntegerData where
  base := b
  one_lt_base := hb
  digit i n := n % b i
  digit_modEq i n := Int.mod_modEq n (b i)
  digit_congr _ {_ _} h := h
  digit_zero _ := Int.zero_emod _

private theorem standard_step (b : ℕ → ℤ) (hb : ∀ i, 1 < b i) (i : ℕ) (z : ℤ) :
    (standard b hb).step i z = z / b i := by
  change (z - z % b i) / b i = z / b i
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ (by have := hb i; omega)]

-- Ordinary mixed-radix digits do not represent a negative integer, even with varying radices.
private theorem standard_trajectory_neg (b : ℕ → ℤ) (hb : ∀ i, 1 < b i) {z : ℤ}
    (hz : z < 0) (i : ℕ) : (standard b hb).trajectory z i < 0 := by
  induction i with
  | zero => exact hz
  | succ i ih =>
    rw [CanonicalIntegerData.trajectory_succ, standard_step]
    exact Int.ediv_neg_of_neg_of_pos ih (by have := hb i; omega)

private theorem standard_terminates (b : ℕ → ℤ) (hb : ∀ i, 1 < b i) (z : ℤ) (hz : 0 ≤ z) :
    ∃ N, (standard b hb).trajectory z N = 0 := by
  let C := standard b hb
  have h (m : ℕ) : ∀ i, C.trajectory z i = m → ∃ N, C.trajectory z N = 0 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i hi
      by_cases hm : m = 0
      · exact ⟨i, by simpa [hm] using hi⟩
      have he : C.trajectory z (i + 1) = (m : ℤ) / b i := by
        rw [CanonicalIntegerData.trajectory_succ, hi, standard_step]
      have hbase : 0 < b i := by have := hb i; omega
      have hq : 0 ≤ (m : ℤ) / b i := Int.ediv_nonneg (Int.natCast_nonneg _) hbase.le
      have hm' : (m : ℤ) < (m : ℤ) * b i := by
        have hp := Int.mul_pos (a := (m : ℤ)) (b := b i - 1)
          (by omega) (by have := hb i; omega)
        rw [Int.mul_sub, Int.mul_one] at hp
        omega
      have hlt := Int.ediv_lt_of_lt_mul hbase hm'
      exact ih ((m : ℤ) / b i).natAbs (by omega) (i + 1)
        (he.trans (Int.natAbs_of_nonneg hq).symm)
  exact h z.natAbs 0 (Int.natAbs_of_nonneg hz).symm

-- The standard sumset is exactly the set of nonnegative integers.
example (b : ℕ → ℤ) (hb : ∀ i, 1 < b i) (z : ℤ) :
    z ∈ (standard b hb).sumset ↔ 0 ≤ z := by
  rw [CanonicalIntegerData.mem_sumset_iff]
  refine ⟨?_, standard_terminates b hb z⟩
  rintro ⟨N, hN⟩
  by_contra hn
  have := standard_trajectory_neg b hb (z := z) (by omega) N
  omega

private def balanced : CanonicalIntegerData where
  base _ := 3
  one_lt_base _ := by decide
  digit _ z := (z + 1) % 3 - 1
  digit_modEq _ z := by
    change (((z + 1) % 3 - 1) % 3 : ℤ) = z % 3
    omega
  digit_congr _ {m n} h := by
    change m % 3 = n % 3 at h
    omega
  digit_zero _ := by decide

private def negabinary : CanonicalIntegerData where
  base _ := 2
  one_lt_base _ := by decide
  digit i z := if i % 2 = 0 then z % 2 else -(z % 2)
  digit_modEq i z := by
    change (if i % 2 = 0 then z % 2 else -(z % 2)) % 2 = z % 2
    split <;> omega
  digit_congr i {m n} h := by
    change m % 2 = n % 2 at h
    rw [h]
  digit_zero i := by simp

-- The two signed systems have the digit sets in Zabolotskii's Examples 4 and 5.
example (i : ℕ) : balanced.digitSet i = ({-1, 0, 1} : Set ℤ) := by
  ext z
  change (∃ n : ℤ, (n + 1) % 3 - 1 = z) ↔ z = -1 ∨ z = 0 ∨ z = 1
  constructor
  · rintro ⟨n, rfl⟩
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨-1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

example (i : ℕ) : negabinary.digitSet i = ({0, (-1) ^ i} : Set ℤ) := by
  have hs (k : ℕ) : (-1 : ℤ) ^ k = if k % 2 = 0 then 1 else -1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, ih]
      split <;> split <;> first | decide | omega
  ext z
  change (∃ n : ℤ, (if i % 2 = 0 then n % 2 else -(n % 2)) = z) ↔
    z = 0 ∨ z = (-1) ^ i
  rw [hs]
  by_cases hi : i % 2 = 0 <;> simp only [hi, ite_true, ite_false]
  · constructor
    · rintro ⟨n, hn⟩; omega
    · rintro (rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
  · constructor
    · rintro ⟨n, hn⟩; omega
    · rintro (rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩

-- The signed examples terminate whenever each nonzero residual strictly decreases in absolute
-- value, within one or two steps from its current place.
private theorem complete_of_descent (C : CanonicalIntegerData)
    (hd : ∀ i z, z ≠ 0 → (C.step i z).natAbs < z.natAbs ∨
      (C.step (i + 1) (C.step i z)).natAbs < z.natAbs) : IsAdditiveSystem C.place := by
  refine C.isAdditiveSystem_iff.mpr fun n => ?_
  have h (m : ℕ) : ∀ i, (C.trajectory n i).natAbs = m → ∃ N, C.trajectory n N = 0 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i hi
      by_cases hz : C.trajectory n i = 0
      · exact ⟨i, hz⟩
      rcases hd i (C.trajectory n i) hz with h₁ | h₂
      · exact ih _ (by simpa [hi] using h₁) (i + 1) rfl
      · exact ih _ (by simpa [hi] using h₂) (i + 1 + 1) rfl
  exact h n.natAbs 0 rfl

example : IsAdditiveSystem balanced.place := by
  apply complete_of_descent
  intro i z hz
  left
  change (((z - ((z + 1) % 3 - 1)) / 3 : ℤ)).natAbs < z.natAbs
  omega

example : IsAdditiveSystem negabinary.place := by
  apply complete_of_descent
  intro i z hz
  change (((z - (if i % 2 = 0 then z % 2 else -(z % 2))) / 2 : ℤ)).natAbs < z.natAbs ∨
    _
  by_cases hlarge : 1 < z.natAbs
  · left
    split <;> omega
  · right
    have hsign : z = 1 ∨ z = -1 := by omega
    generalize hq : negabinary.step i z = q
    change (((q - (if (i + 1) % 2 = 0 then q % 2 else -(q % 2))) / 2 : ℤ)).natAbs < z.natAbs
    change (z - (if i % 2 = 0 then z % 2 else -(z % 2))) / 2 = q at hq
    split at hq <;> split <;> omega

-- The paper's balanced-ternary expansion of −35 reaches zero after four digits.
example : balanced.trajectory (-35) 4 = 0 := by decide

-- A negative negabinary input is handled by alternating representatives, not negative radices.
example : negabinary.trajectory (-7) 4 = 0 := by decide

-- Zero is already represented by the empty sum, even in incomplete presentations.
example (C : CanonicalIntegerData) : (0 : ℤ) ∈ C.sumset :=
  (C.mem_sumset_iff 0).mpr ⟨0, rfl⟩

-- The first two places of Zabolotskii's Non-example 1 can be swapped.
private def swappedPlaces (b : Bool) : CanonicalIntegerData where
  base i := if i = (if b then 0 else 1) then 3 else 2
  one_lt_base i := by by_cases h : i = (if b then 0 else 1) <;> simp [h]
  digit i z := if i = 0 then (if b then 2 * ((2 * z) % 3) else 3 * (z % 2))
    else z % (if i = (if b then 0 else 1) then 3 else 2)
  digit_modEq i z := by
    cases b <;> by_cases hi : i = 0
    · subst i; change (3 * (z % 2)) % 2 = z % 2; omega
    · simpa [hi] using Int.mod_modEq z (if i = 1 then 3 else 2)
    · subst i; change (2 * ((2 * z) % 3)) % 3 = z % 3; omega
    · simpa [hi] using Int.mod_modEq z (if i = 0 then 3 else 2)
  digit_congr i {m n} h := by
    cases b <;> by_cases hi : i = 0
    · subst i; change m % 2 = n % 2 at h
      change 3 * (m % 2) = 3 * (n % 2)
      rw [h]
    · simpa [hi] using (show m % (if i = 1 then 3 else 2) = _ from h)
    · subst i; change m % 3 = n % 3 at h
      change 2 * ((2 * m) % 3) = 2 * ((2 * n) % 3)
      omega
    · simpa [hi] using (show m % (if i = 0 then 3 else 2) = _ from h)
  digit_zero i := by cases b <;> by_cases hi : i = 0 <;> simp [hi]

private theorem swapped_place_first : (swappedPlaces false).place 0 =
    (swappedPlaces true).place 1 := by
  ext x
  change (∃ y : ℤ, (∃ z : ℤ, 3 * (z % 2) = y) ∧ 1 * y = x) ↔
    ∃ y : ℤ, (∃ z : ℤ, z % 2 = y) ∧ 3 * y = x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, by simp⟩
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, by simp⟩

private theorem swapped_place_second : (swappedPlaces false).place 1 =
    (swappedPlaces true).place 0 := by
  ext x
  change (∃ y : ℤ, (∃ z : ℤ, z % 3 = y) ∧ 2 * y = x) ↔
    ∃ y : ℤ, (∃ z : ℤ, 2 * ((2 * z) % 3) = y) ∧ 1 * y = x
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    refine ⟨_, ⟨2 * z, rfl⟩, ?_⟩
    omega
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, ⟨2 * z, rfl⟩, by simp⟩

private theorem swapped_place_tail (k : ℕ) : (swappedPlaces false).place (k + 2) =
    (swappedPlaces true).place (k + 2) := by
  have hw : (swappedPlaces false).weight (k + 2) = (swappedPlaces true).weight (k + 2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      unfold CanonicalIntegerData.weight at *
      rw [show k + 1 + 2 = k + 2 + 1 by omega,
        Finset.prod_range_succ (swappedPlaces false).base (k + 2),
        Finset.prod_range_succ (swappedPlaces true).base (k + 2), ih]
      simp [swappedPlaces, show k + 2 ≠ 1 by omega]
  have hd : (swappedPlaces false).digit (k + 2) = (swappedPlaces true).digit (k + 2) := by
    funext z
    simp [swappedPlaces, show k + 2 ≠ 1 by omega]
  simp only [CanonicalIntegerData.place, CanonicalIntegerData.digitSet, hw, hd]

-- Equal unordered collections need not give equal trajectories from the same integer.
example : (swappedPlaces false).collection = (swappedPlaces true).collection ∧
    (swappedPlaces false).trajectory 2 1 ≠ (swappedPlaces true).trajectory 2 1 := by
  refine ⟨?_, by decide⟩
  ext A
  constructor
  · rintro ⟨i, rfl⟩
    match i with
    | 0 => exact ⟨1, swapped_place_first.symm⟩
    | 1 => exact ⟨0, swapped_place_second.symm⟩
    | k + 2 => exact ⟨k + 2, (swapped_place_tail k).symm⟩
  · rintro ⟨i, rfl⟩
    match i with
    | 0 => exact ⟨1, swapped_place_second⟩
    | 1 => exact ⟨0, swapped_place_first⟩
    | k + 2 => exact ⟨k + 2, swapped_place_tail k⟩

end MathlibExtTest.Combinatorics.Additive.CanonicalIntegerCollections
