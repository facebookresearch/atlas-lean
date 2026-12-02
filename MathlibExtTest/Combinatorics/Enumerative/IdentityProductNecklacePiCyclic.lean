/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.HomogeneousNecklace
import MathlibExt.Combinatorics.Enumerative.IdentityProductNecklacePiCyclic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for identity-product necklaces over a product of cyclic groups -/

open MetaMathlibExt

-- In the cyclic group of order 6, two elements have fourth power one.
example : Fintype.card {x : Multiplicative (ZMod 6) // x ^ (4 : ℕ) = 1} = 2 := by
  rw [card_pow_eq_one_zmod 6 4]
  decide

-- The zero exponent counts every element, even when the order is not prime.
example : Fintype.card {x : Multiplicative (ZMod 6) // x ^ (0 : ℕ) = 1} = 6 := by
  rw [card_pow_eq_one_zmod 6 0]
  decide

-- With no factors (`m = 0`) the group is trivial and there is exactly one necklace: the formula
-- gives `(1 / n) ∑_{d ∣ n} φ(n / d) = 1` by Gauss's identity `∑_{d ∣ n} φ(d) = n`.
example (n : ℕ) (hn : 0 < n) :
    (Set.ncard {O : Set (Fin n → ∀ i : Fin 0, Multiplicative (ZMod ((![] : Fin 0 → ℕ) i))) |
        ∃ x, (List.ofFn x).prod = 1 ∧ O = tupleRotationOrbit x} : ℚ) = 1 := by
  have : ∀ i : Fin 0, NeZero ((![] : Fin 0 → ℕ) i) := fun i => i.elim0
  rw [identityProductNecklace_count_pi_cyclic 0 ![] n hn]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [← Nat.cast_sum, Nat.sum_div_divisors n Nat.totient, Nat.sum_totient]
  field_simp

-- For `n = 1` the only identity-product tuple is `(1)`, whatever the factors are.
example (m : ℕ) (k : Fin m → ℕ) [∀ i, NeZero (k i)] :
    (Set.ncard {O : Set (Fin 1 → ∀ i, Multiplicative (ZMod (k i))) |
        ∃ x, (List.ofFn x).prod = 1 ∧ O = tupleRotationOrbit x} : ℚ) = 1 := by
  rw [identityProductNecklace_count_pi_cyclic m k 1 one_pos]
  simp

-- `G = C₂ × C₂` and `n = 3`. By Burnside's lemma, by hand: the identity fixes all `4 ^ 2 = 16`
-- identity-product triples, and each of the two other rotations fixes only the constant triples
-- `(a, a, a)` with `a ^ 3 = 1`, that is `a = 1`; so there are `(16 + 1 + 1) / 3 = 6` necklaces.
example : (Set.ncard {O : Set (Fin 3 → ∀ i : Fin 2, Multiplicative (ZMod (![2, 2] i))) |
        ∃ x, (List.ofFn x).prod = 1 ∧ O = tupleRotationOrbit x} : ℚ) = 6 := by
  have : ∀ i : Fin 2, NeZero ((![2, 2] : Fin 2 → ℕ) i) := fun i => by
    fin_cases i <;> exact ⟨by decide⟩
  rw [identityProductNecklace_count_pi_cyclic 2 ![2, 2] 3 (by norm_num),
    show Nat.divisors 3 = {1, 3} from rfl]
  simp [Fin.prod_univ_two, Nat.totient_prime Nat.prime_three]
  norm_num

-- `G = C₆` and `n = 4`. By hand: the identity fixes all `6 ^ 3 = 216` identity-product tuples,
-- the rotations by one and by three steps fix the constant tuples `(a, a, a, a)` with `a ^ 4 = 1`
-- (two of them), and the rotation by two steps fixes the tuples `(a, b, a, b)` with
-- `(a b) ^ 2 = 1` (twelve of them); so there are `(216 + 2 + 12 + 2) / 4 = 58` necklaces.
example : (Set.ncard {O : Set (Fin 4 → ∀ i : Fin 1, Multiplicative (ZMod (![6] i))) |
        ∃ x, (List.ofFn x).prod = 1 ∧ O = tupleRotationOrbit x} : ℚ) = 58 := by
  have : ∀ i : Fin 1, NeZero ((![6] : Fin 1 → ℕ) i) := fun i => by
    fin_cases i; exact ⟨by decide⟩
  rw [identityProductNecklace_count_pi_cyclic 1 ![6] 4 (by norm_num),
    show Nat.divisors 4 = {1, 2, 4} from rfl]
  simp [Finset.sum_insert, show Nat.totient 4 = 2 from rfl, show Nat.totient 2 = 1 from rfl]
  norm_num

private abbrev C₂ := Multiplicative (ZMod 2)

-- A one-entry tuple has no nontrivial adjacent difference.
example (x : Fin 1 → C₂) : (cyclicTupleDifference x).val 0 = 1 := by
  rw [cyclicTupleDifference_apply]
  simp

-- At the middle and last bead of (1, (0 1), (1 2)), composition is ordered and wraps to 1.
example :
    let x : Fin 3 → Equiv.Perm (Fin 3) := ![1, Equiv.swap 0 1, Equiv.swap 1 2]
    (cyclicTupleDifference x).val 1 = Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      (cyclicTupleDifference x).val 2 = Equiv.swap 1 2 := by
  dsimp only
  rw [cyclicTupleDifference_apply, cyclicTupleDifference_apply]
  decide

private abbrev necklaceOrbit {n : ℕ} (x : Fin n → C₂) : Set (Fin n → C₂) :=
  {y | ∃ (m : ℕ) (h : C₂), y = fun i => h * x ((finRotate n ^ m) i)}

-- With one coordinate, a single left multiplier sends any bead to any other bead.
example : (Set.ncard {O : Set (Fin 1 → C₂) | ∃ x, O = necklaceOrbit x} : ℚ) = 1 := by
  have h (x : Fin 1 → C₂) : necklaceOrbit x = Set.univ := by
    ext y
    refine ⟨fun _ => Set.mem_univ _, fun _ => ⟨0, y 0 * (x 0)⁻¹, funext fun i => ?_⟩⟩
    rw [Subsingleton.elim i 0]
    simp
  simp only [h, exists_const, Set.ofPred_eq_eq_singleton, Set.ncard_singleton, Nat.cast_one]

-- For C₂ and length two, the two classes are the constant and the nonconstant tuples.
-- A permutation and a left multiplier preserve this distinction. Within either class,
-- a left multiplier alone suffices (verified by finite enumeration of the two colors).
private theorem necklaceOrbit_two_iff (x y : Fin 2 → C₂) :
    y ∈ necklaceOrbit x ↔ (x 0 = x 1 ↔ y 0 = y 1) := by
  constructor
  · rintro ⟨m, g, rfl⟩
    have h (σ : Equiv.Perm (Fin 2)) : x 0 = x 1 ↔ x (σ 0) = x (σ 1) := by
      have hx : ∀ a b : Fin 2, a ≠ b → (x 0 = x 1 ↔ x a = x b) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
      exact hx _ _ (σ.injective.ne (by decide))
    simpa only [mul_right_inj] using h (finRotate 2 ^ m)
  · have h : ∀ a b : Fin 2 → C₂,
        (a 0 = a 1 ↔ b 0 = b 1) → ∃ g : C₂, b = fun i => g * a i := by decide
    intro he
    obtain ⟨g, hg⟩ := h x y he
    exact ⟨0, g, by simpa using hg⟩

example : (Set.ncard {O : Set (Fin 2 → C₂) | ∃ x, O = necklaceOrbit x} : ℚ) = 2 := by
  let a : Fin 2 → C₂ := ![1, 1]
  let b : Fin 2 → C₂ := ![1, Multiplicative.ofAdd 1]
  have ha : a 0 = a 1 := by decide
  have hb : b 0 ≠ b 1 := by decide
  have hone : necklaceOrbit a ≠ necklaceOrbit b := by
    intro h
    have hm : a ∈ necklaceOrbit a := (necklaceOrbit_two_iff a a).2 Iff.rfl
    rw [h, necklaceOrbit_two_iff] at hm
    exact hb (hm.mpr ha)
  have hset : {O : Set (Fin 2 → C₂) | ∃ x, O = necklaceOrbit x} =
      {necklaceOrbit a, necklaceOrbit b} := by
    ext O
    constructor
    · rintro ⟨x, rfl⟩
      have horbit (y : Fin 2 → C₂) (h : x 0 = x 1 ↔ y 0 = y 1) :
          necklaceOrbit x = necklaceOrbit y := by
        ext z
        simp only [necklaceOrbit_two_iff, h]
      by_cases hx : x 0 = x 1
      · rw [horbit a (iff_of_true hx ha)]
        exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
          (horbit b (iff_of_false hx hb)))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rintro (rfl | rfl)
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
  rw [hset, Set.ncard_pair hone]
  norm_num

-- Client: at length two the divisor formula also gives two orbits.
example : (Set.ncard {O : Set (Fin 2 → C₂) | ∃ x, O = necklaceOrbit x} : ℚ) = 2 := by
  rw [homogeneousNecklace_count C₂ 2 (by decide), show Nat.divisors 2 = {1, 2} from rfl]
  simp only [Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    card_pow_eq_one_zmod, Fintype.card_multiplicative, ZMod.card]
  norm_num [Nat.totient_prime Nat.prime_two]
