/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA365179.Statement
public import Mathlib.Tactic.NormNum
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Nth


@[expose] public section

open OpenConjectures.NumberTheory.OeisA365179

example : automorphismOrderPowerFormula 3 = 2187 := by decide
example : automorphismOrderPowerFormula 5 = 15625 := by decide
example : automorphismOrderPowerFormula 7 = 823543 := by decide
example : finiteAutomorphismOrderCandidate 0 = 0 := by rfl
example : finiteAutomorphismOrderCandidate 1 = 2 := by rfl
example : ¬ HasFiniteAutomorphismPowerOrder 3 0 := by
  rintro ⟨⟨k, hk, h⟩, _⟩
  have hpos : 0 < (3 : ℕ) ^ k := by positivity
  omega
example (h : least_finite_automorphism_prime_power_order) (n : ℕ) (hn : 2 ≤ n) :
    HasFiniteAutomorphismPowerOrder (Nat.nth Nat.Prime (n - 1))
      (finiteAutomorphismOrderCandidate n) := by
  have claim : ∀ n : ℕ, 2 ≤ n →
      let p := Nat.nth Nat.Prime (n - 1)
      HasFiniteAutomorphismPowerOrder p (finiteAutomorphismOrderCandidate n) ∧
        ∀ m : ℕ, HasFiniteAutomorphismPowerOrder p m →
          finiteAutomorphismOrderCandidate n ≤ m := h
  exact (claim n hn).1

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : least_finite_automorphism_prime_power_order) :
    (∀ n : ℕ, 2 ≤ n →
    let p := Nat.nth Nat.Prime (n - 1)
    HasFiniteAutomorphismPowerOrder p (finiteAutomorphismOrderCandidate n) ∧
      ∀ m : ℕ, HasFiniteAutomorphismPowerOrder p m → finiteAutomorphismOrderCandidate n ≤ m) := by
  exact h

example (h :
    (∀ n : ℕ, 2 ≤ n →
    let p := Nat.nth Nat.Prime (n - 1)
    HasFiniteAutomorphismPowerOrder p (finiteAutomorphismOrderCandidate n) ∧
      ∀ m : ℕ, HasFiniteAutomorphismPowerOrder p m → finiteAutomorphismOrderCandidate n ≤ m)) :
        least_finite_automorphism_prime_power_order := by
  exact h

-- The finite-group requirement includes nontriviality and the actual automorphism card.
example (p m : ℕ) (h : HasFiniteAutomorphismPowerOrder p m) :
    (∃ k : ℕ, 0 < k ∧ m = p ^ k) ∧
      ∃ G : Type, ∃ _ : Group G, ∃ _ : Fintype G, ∃ _ : Fintype (MulAut G),
        1 < Fintype.card G ∧ Fintype.card (MulAut G) = m := by
  exact h

-- A finite cyclic group witnesses that the attained-order predicate has genuine members.
example : HasFiniteAutomorphismPowerOrder 2 2 := by
  let G := Multiplicative (ZMod 3)
  let _ : Fintype G := inferInstance
  let _ : Fintype (MulAut G) := Fintype.ofFinite (MulAut G)
  have hcard : Fintype.card G = 3 := by
    change Fintype.card (ZMod 3) = 3
    exact ZMod.card 3
  have haut : Fintype.card (MulAut G) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsCyclic.card_mulAut,
      Nat.card_eq_fintype_card, hcard]
    decide
  refine ⟨⟨1, by decide, by decide⟩, G, inferInstance, inferInstance, inferInstance, ?_, haut⟩
  rw [hcard]
  decide

-- The sourced sequence uses the n-th prime, including its first nonspecial indices.
example : finiteAutomorphismOrderCandidate 2 = 2187 := by
  simp [finiteAutomorphismOrderCandidate, Nat.nth_prime_one_eq_three,
    automorphismOrderPowerFormula]
example : finiteAutomorphismOrderCandidate 3 = 15625 := by
  simp [finiteAutomorphismOrderCandidate, Nat.nth_prime_two_eq_five,
    automorphismOrderPowerFormula]
example : finiteAutomorphismOrderCandidate 4 = 823543 := by
  simp [finiteAutomorphismOrderCandidate, Nat.nth_prime_three_eq_seven,
    automorphismOrderPowerFormula]
