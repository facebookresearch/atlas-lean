/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics
public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-! Tests for the statistics of RNA secondary structures.

* `structs`: the structures on `4` points with minimum hairpin `1`, and on `0` points.
* `S` and `total`: for `m = 0` and `m = 1` and `n = 0, …, 4`, the values of `S_n`, of the number
  `P_n` of base pairs and of the number `U_n` of unpaired points summed over all structures,
  evaluated from the definitions after `structures_unit_eq`. For `m = 0` the values of `S_n` are
  the Motzkin numbers `1, 1, 2, 4, 9`, for `m = 1` the Stein–Waterman numbers `1, 1, 1, 2, 4`.
* `unpaired`: on a structure it counts the points in no pair (`unpaired_eq_card_filter`); on a
  set of pairs that shares a point it does not, and `unpaired_add_two_mul_card` fails there.
* `total_unpaired_add_two_mul_total_card`: `U_4` computed from `S_4` and `P_4` agrees with the
  enumeration. -/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics

open Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics
open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.RNA.PartitionFunction

/-! ### Structures -/

/-- The four structures on `4` points with minimum hairpin `1`. -/
example : structs 1 4 = {∅, {(0, 2)}, {(0, 3)}, {(1, 3)}} := by
  rw [structs, structures_unit_eq]
  decide

/-- The empty structure is the only one on no points. -/
example : structs 0 0 = {∅} := by
  rw [structs, structures_unit_eq]
  decide

/-! ### Numbers of structures, base pairs and unpaired points

`S m n` and `total m n f` are casts of natural numbers, which `decide` evaluates. -/

theorem S_eq_cast (m n : ℕ) : S m n = ((structs m n).card : ℝ) := rfl

theorem total_eq_cast (m n : ℕ) (f : Finset (ℕ × ℕ) → ℕ) :
    total m n f = ((∑ P ∈ structs m n, f P : ℕ) : ℝ) := by
  rw [total, Nat.cast_sum]

/-- `S_n`, `P_n` and `U_n` for `m = 0` and `n = 0, …, 4`. -/
example : (structs 0 0).card = 1 ∧ ∑ P ∈ structs 0 0, P.card = 0 ∧
    ∑ P ∈ structs 0 0, unpaired 0 P = 0 := by
  rw [structs, structures_unit_eq]
  decide

example : (structs 0 1).card = 1 ∧ ∑ P ∈ structs 0 1, P.card = 0 ∧
    ∑ P ∈ structs 0 1, unpaired 1 P = 1 := by
  rw [structs, structures_unit_eq]
  decide

example : (structs 0 2).card = 2 ∧ ∑ P ∈ structs 0 2, P.card = 1 ∧
    ∑ P ∈ structs 0 2, unpaired 2 P = 2 := by
  rw [structs, structures_unit_eq]
  decide

example : (structs 0 3).card = 4 ∧ ∑ P ∈ structs 0 3, P.card = 3 ∧
    ∑ P ∈ structs 0 3, unpaired 3 P = 6 := by
  rw [structs, structures_unit_eq]
  decide

theorem values_zero_four : (structs 0 4).card = 9 ∧ ∑ P ∈ structs 0 4, P.card = 10 ∧
    ∑ P ∈ structs 0 4, unpaired 4 P = 16 := by
  rw [structs, structures_unit_eq]
  decide

/-- `S_n`, `P_n` and `U_n` for `m = 1` and `n = 0, …, 4`. -/
example : (structs 1 0).card = 1 ∧ ∑ P ∈ structs 1 0, P.card = 0 ∧
    ∑ P ∈ structs 1 0, unpaired 0 P = 0 := by
  rw [structs, structures_unit_eq]
  decide

example : (structs 1 1).card = 1 ∧ ∑ P ∈ structs 1 1, P.card = 0 ∧
    ∑ P ∈ structs 1 1, unpaired 1 P = 1 := by
  rw [structs, structures_unit_eq]
  decide

example : (structs 1 2).card = 1 ∧ ∑ P ∈ structs 1 2, P.card = 0 ∧
    ∑ P ∈ structs 1 2, unpaired 2 P = 2 := by
  rw [structs, structures_unit_eq]
  decide

example : (structs 1 3).card = 2 ∧ ∑ P ∈ structs 1 3, P.card = 1 ∧
    ∑ P ∈ structs 1 3, unpaired 3 P = 4 := by
  rw [structs, structures_unit_eq]
  decide

theorem values_one_four : (structs 1 4).card = 4 ∧ ∑ P ∈ structs 1 4, P.card = 3 ∧
    ∑ P ∈ structs 1 4, unpaired 4 P = 10 := by
  rw [structs, structures_unit_eq]
  decide

/-- The same values as reals: `S_4 = 4`, `P_4 = 3` and `U_4 = 10` for `m = 1`. -/
example : S 1 4 = 4 ∧ total 1 4 Finset.card = 3 ∧ total 1 4 (unpaired 4) = 10 := by
  obtain ⟨h₁, h₂, h₃⟩ := values_one_four
  rw [S_eq_cast, total_eq_cast, total_eq_cast, h₁, h₂, h₃]
  norm_num

/-! ### Unpaired points -/

/-- The nested pairs `(0, 4)` and `(1, 3)`. -/
abbrev nested : Finset (ℕ × ℕ) := {(0, 4), (1, 3)}

/-- Two pairs that share the point `0`. -/
abbrev sharing : Finset (ℕ × ℕ) := {(0, 1), (0, 2)}

/-- The nested pairs form a structure on `5` points with minimum hairpin `1`, whose only point in
no pair is `2`. -/
theorem nested_mem_structs : nested ∈ structs 1 5 := by
  rw [structs, mem_structures]
  decide

example : unpaired 5 nested = 1 ∧
    ((Finset.range 5).filter fun i => ∀ p ∈ nested, p.1 ≠ i ∧ p.2 ≠ i) = {2} := by
  decide

example : unpaired 5 nested =
    ((Finset.range 5).filter fun i => ∀ p ∈ nested, p.1 ≠ i ∧ p.2 ≠ i).card :=
  unpaired_eq_card_filter nested_mem_structs

/-- Pairs that share a point form no structure. On `4` points `n - 2 |P|` is then `0`, though
the point `3` is in no pair, and on `3` points `unpaired n P + 2 |P| = 4 ≠ 3`. -/
example : sharing ∉ structs 0 4 ∧ unpaired 4 sharing = 0 ∧
    ((Finset.range 4).filter fun i => ∀ p ∈ sharing, p.1 ≠ i ∧ p.2 ≠ i) = {3} := by
  rw [structs, mem_structures]
  decide

example : sharing ∉ structs 0 3 ∧ unpaired 3 sharing + 2 * sharing.card = 4 := by
  rw [structs, mem_structures]
  decide

/-! ### The identity at concrete arguments -/

/-- `U_4 = 4 S_4 - 2 P_4` from the identity agrees with the enumeration, for `m = 0` and
`m = 1`. -/
example : total 0 4 (unpaired 4) = 16 := by
  obtain ⟨h₁, h₂, -⟩ := values_zero_four
  have h := total_unpaired_add_two_mul_total_card 0 4
  rw [S_eq_cast, total_eq_cast _ _ Finset.card, h₁, h₂] at h
  push_cast at h
  linarith

example : total 1 4 (unpaired 4) = 10 := by
  obtain ⟨h₁, h₂, -⟩ := values_one_four
  have h := total_unpaired_add_two_mul_total_card 1 4
  rw [S_eq_cast, total_eq_cast _ _ Finset.card, h₁, h₂] at h
  push_cast at h
  linarith

example (m n : ℕ) : 0 < S m n := S_pos m n

end DomainsTest.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics
