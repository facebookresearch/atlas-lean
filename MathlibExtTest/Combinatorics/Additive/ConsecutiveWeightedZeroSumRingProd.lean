/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import MathlibExt.Combinatorics.Additive.ConsecutiveWeightedZeroSumRingProd
import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum

open Finset MetaMathlibExt

-- The only allowed weight acts as the identity, so these are ordinary consecutive sums.
private theorem hasBlock_iff {G W : Type*} [AddCommGroup G] {k : ℕ} (A : Set W) (w : W)
    (hA : ∀ a, a ∈ A ↔ a = w) (act : W → G → G) (hw : ∀ g, act w g = g) (x : Fin k → G) :
    (∃ s t : Fin k, s ≤ t ∧ ∃ a : Fin k → W, (∀ i ∈ Icc s t, a i ∈ A) ∧
      ∑ i ∈ Icc s t, act (a i) (x i) = 0) ↔
    ∃ s t : Fin k, s ≤ t ∧ ∑ i ∈ Icc s t, x i = 0 := by
  constructor
  · rintro ⟨s, t, hst, a, ha, hsum⟩
    refine ⟨s, t, hst, ?_⟩
    rwa [sum_congr rfl (fun i hi => by rw [(hA _).mp (ha i hi), hw])] at hsum
  · rintro ⟨s, t, hst, hsum⟩
    exact ⟨s, t, hst, fun _ => w, fun _ _ => (hA _).mpr rfl, by simpa only [hw] using hsum⟩

private theorem least_singleton_weight {G W : Type*} [AddCommGroup G] [Fintype G]
    (A : Set W) (w : W) (hA : ∀ a, a ∈ A ↔ a = w)
    (act : W → G → G) (hw : ∀ g, act w g = g) :
    IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → G, ∃ s t : Fin k, s ≤ t ∧ ∃ a : Fin k → W,
      (∀ i ∈ Icc s t, a i ∈ A) ∧ ∑ i ∈ Icc s t, act (a i) (x i) = 0} (Fintype.card G) := by
  simpa only [hasBlock_iff A w hA act hw,
    hasBlock_iff ({1} : Set ℤ) 1 (fun _ => Set.mem_singleton_iff) (· • ·) (one_smul ℤ)] using
    consecutive_constant_eq_card G

set_option quotPrecheck false in
local notation "firstSet" m:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod m,
  ∃ s t : Fin k, s ≤ t ∧ ∃ a : Fin k → ℤ,
    (∀ i ∈ Icc s t, a i ∈ ({1} : Set ℤ)) ∧ ∑ i ∈ Icc s t, a i • x i = 0}

set_option quotPrecheck false in
local notation "secondSet" => {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod 3,
  ∃ s t : Fin k, s ≤ t ∧ ∃ a : Fin k → ZMod 3,
    (∀ i ∈ Icc s t, a i ∈ ({1} : Set (ZMod 3))) ∧ ∑ i ∈ Icc s t, a i • x i = 0}

set_option quotPrecheck false in
local notation "prodSet" m:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod m × ZMod 3,
  ∃ s t : Fin k, s ≤ t ∧ ∃ a : Fin k → ℤ × ZMod 3,
    (∀ i ∈ Icc s t, a i ∈ ({1} : Set ℤ) ×ˢ ({1} : Set (ZMod 3))) ∧
      ∑ i ∈ Icc s t, ((a i).1 • (x i).1, (a i).2 • (x i).2) = 0}

private theorem firstLeast (m : ℕ) [NeZero m] : IsLeast (firstSet m) m := by
  simpa only [ZMod.card] using
    least_singleton_weight (G := ZMod m) ({1} : Set ℤ) 1 (fun _ => Set.mem_singleton_iff)
      (· • ·) (one_smul ℤ)

private theorem secondLeast : IsLeast secondSet 3 := by
  simpa only [ZMod.card] using
    least_singleton_weight (G := ZMod 3) ({1} : Set (ZMod 3)) 1 (fun _ => Set.mem_singleton_iff)
      (· • ·) (one_smul (ZMod 3))

private theorem prodLeast (m : ℕ) [NeZero m] : IsLeast (prodSet m) (m * 3) := by
  have hA (a : ℤ × ZMod 3) : a ∈ ({1} : Set ℤ) ×ˢ ({1} : Set (ZMod 3)) ↔ a = (1, 1) := by
    simp [Prod.ext_iff]
  simpa only [Fintype.card_prod, ZMod.card] using
    least_singleton_weight _ _ hA (G := ZMod m × ZMod 3)
      (fun a x => (a.1 • x.1, a.2 • x.2)) (fun x => by simp)

-- The five-term obstruction tests intervals inside blocks, with one separator, and with two.
example : ∀ s t : Fin 5, s ≤ t →
    ∑ i ∈ Icc s t, (![(1, 0), (0, 1), (1, 0), (0, 1), (1, 0)] : Fin 5 → ZMod 2 × ZMod 3) i
      ≠ 0 := by decide

-- When the first constant is one, the obstruction consists only of the two separators.
example : ∀ s t : Fin 2, s ≤ t →
    ∑ i ∈ Icc s t, (![(0, 1), (0, 1)] : Fin 2 → ZMod 1 × ZMod 3) i ≠ 0 := by decide

-- Compute the product thresholds independently, including the length-one factor.
example : IsLeast (prodSet 2) 6 := prodLeast 2
example : IsLeast (prodSet 1) 3 := prodLeast 1

-- Clients use the public theorem with distinct scalar rings.
example : 2 * 3 ≤ (6 : ℕ) :=
  consecutive_prod_ring_ge ({1} : Set ℤ) ({1} : Set (ZMod 3)) (firstLeast 2) secondLeast (prodLeast 2)

example : 1 * 3 ≤ (3 : ℕ) :=
  consecutive_prod_ring_ge ({1} : Set ℤ) ({1} : Set (ZMod 3)) (firstLeast 1) secondLeast (prodLeast 1)
