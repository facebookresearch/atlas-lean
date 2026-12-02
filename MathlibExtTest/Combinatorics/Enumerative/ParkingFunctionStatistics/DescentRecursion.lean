/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatistics

/-! # Tests for the parking-function descent-set recursion -/

namespace MathlibExtTest.ParkingFunctionStatistics.DescentRecursion

open MetaMathlibExt

private def upperTailOK {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ k : Fin n, (Finset.univ.filter (fun i => k ≤ f i)).card ≤ n - k.val

private instance {n : ℕ} (f : Fin n → Fin n) : Decidable (upperTailOK f) :=
  inferInstanceAs (Decidable (∀ k : Fin n, (Finset.univ.filter (fun i => k ≤ f i)).card ≤ n - k.val))

private def descents {m n : ℕ} (f : Fin m → Fin n) : Finset ℕ :=
  (Finset.univ.filter (fun i => ∃ j, j.val = i.val + 1 ∧ f j < f i)).image (fun i => i.val + 1)

private def prefixCount (m : ℕ) (J : Finset ℕ) {n : ℕ} (β : Fin n → Fin n) : ℤ :=
  ∑ X ∈ ((Finset.univ.val.map β).powersetCard m).toFinset,
    ((Finset.univ.filter (fun p : Fin m → Fin n =>
      Finset.univ.val.map p = X ∧ descents p = J)).card : ℤ)

private def parkingWithDescents (n : ℕ) (J : Finset ℕ) : Finset (Fin n → Fin n) :=
  (Finset.univ.filter (IsParkingFunction n)).filter fun f => descents f = J

private theorem parking_eq_upperTail (n : ℕ) :
    (Finset.univ.filter (IsParkingFunction n)) = Finset.univ.filter upperTailOK :=
  Finset.filter_congr fun f _ => isParkingFunction_iff_card_filter_ge n f

-- The sorted contents are 000, 001, 002, 011, 012. For a decreasing prefix of length two
-- they give respectively 0, 1, 1, 1, 3 prefixes. The only fully decreasing word is 210;
-- the words descending only at position 1 are 100, 200, 101, 102 and 201.
example : (parkingWithDescents 3 {1, 2}).card = 1 ∧
    (parkingWithDescents 3 {1}).card = 5 ∧
    (∑ β ∈ Finset.univ.filter (fun β : Fin 3 → Fin 3 => upperTailOK β ∧ Monotone β),
      prefixCount 2 {1} β) = 6 := by
  simp only [parkingWithDescents, parking_eq_upperTail]
  decide

-- Use the recursion with the smallest possible nonempty set of descent positions.
example (hne : ({1} : Finset ℕ).Nonempty) :
    let m := ({1} : Finset ℕ).max' hne
    let J := ({1} : Finset ℕ).erase m
    ((parkingWithDescents 2 {1}).card : ℤ) =
      (∑ β ∈ Finset.univ.filter (fun β : Fin 2 → Fin 2 => IsParkingFunction 2 β ∧ Monotone β),
        prefixCount m J β) - (parkingWithDescents 2 J).card := by
  exact parkingFunction_descentSet_recursion 2 {1} (by decide) hne

end MathlibExtTest.ParkingFunctionStatistics.DescentRecursion
