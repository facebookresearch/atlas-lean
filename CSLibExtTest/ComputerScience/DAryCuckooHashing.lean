/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.DAryCuckooHashing
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for d-ary cuckoo hashing and its hashing graph

On two keys in `Fin 3` with two slots in `Fin 2` and two hash functions, the hashing
graph is bipartite with the expected edges, the identity assignment is a matching, and
query and deletion find exactly the stored keys with bounded cost. A second instance on
two keys in `Fin 5` with four slots in `Fin 4` and three key-dependent hash functions
checks that a key is not adjacent to an unselected slot, queries keys sitting in their
second and third candidates, and checks that deletion clears only the queried slot.

Sources: Fotakis, Pagh, Sanders and Spirakis, "Space Efficient Hash Tables with Worst
Case Constant Access Time", Theory of Computing Systems 38(2), 2005; Pagh and Rodler,
"Cuckoo Hashing", Journal of Algorithms 51(2), 2004; Bell and Frieze, "O(1) Insertion
for Random Walk d-ary Cuckoo Hashing up to the Load Threshold", FOCS 2024,
arXiv:2401.14394.
-/

open scoped ENNReal

namespace CSLibExtTest.ComputerScience.DAryCuckooHashing

open Cslib.Algorithms.Lean.DAryCuckooHashing

/-- Two keys in a three-element universe. -/
private def X : Finset (Fin 3) := {0, 1}

/-- Hash functions selecting the slot by index. -/
private def h : Fin 2 → Fin 3 → Fin 2 := fun i _ => i

/-- The identity assignment of the two keys. -/
private def a : ↥X → Fin 2 := fun x => if x.val = 0 then 0 else 1

/-- Slots holding exactly the two keys. -/
private def slots : Fin 2 → Option (Fin 3) := fun y => if y = 0 then some 0 else some 1

private theorem keys_card : X.card = 2 := by decide

private theorem slots_card : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2

private theorem load_factor : (1 : ℝ) = (2 : ℝ) / 2 := by norm_num

private theorem arity : 2 ≤ 2 := le_rfl

/-- The identity assignment is valid. -/
private theorem ha : IsAssignment X h a := by
  unfold IsAssignment
  decide

/-- The slots hold exactly the assigned keys. -/
private theorem hreps : Represents X a slots := by
  unfold Represents
  decide

/-- The space of hash restrictions is nonempty. -/
private theorem hashCard_pos : 0 < Fintype.card (↥X → Fin 2) := Fintype.card_pos

/-- The joint law has one dimension per hash function. -/
private theorem hashCard : Fintype.card (Fin 2 → ↥X → Fin 2) =
    Fintype.card (↥X → Fin 2) ^ 2 := by
  rw [Fintype.card_pi]
  simp [Finset.prod_const, Finset.card_univ]

/-- The uniform weights sum to one. -/
private theorem hashSum : ∑ _ : Fin 2 → ↥X → Fin 2,
    ((Fintype.card (↥X → Fin 2) : ℝ≥0∞)⁻¹ ^ 2) = 1 := by
  have hne : ((Fintype.card (↥X → Fin 2) : ℕ) : ℝ≥0∞) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr hashCard_pos)
  rw [Finset.sum_const, Finset.card_univ, hashCard, nsmul_eq_mul, Nat.cast_pow,
    ← mul_pow, ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _), one_pow]

/-- The uniform law over hash restrictions. -/
private noncomputable def hashLaw : PMF (Fin 2 → ↥X → Fin 2) :=
  PMF.ofFintype (fun _ => (Fintype.card (↥X → Fin 2) : ℝ≥0∞)⁻¹ ^ 2) hashSum

private theorem independent_uniform : ∀ f : Fin 2 → ↥X → Fin 2,
    hashLaw f = (Fintype.card (↥X → Fin 2) : ℝ≥0∞)⁻¹ ^ 2 :=
  fun _ => rfl

private theorem sample : (fun i (x : ↥X) => h i x) ∈ hashLaw.support := by
  have h2pos : 0 < ((Fintype.card (↥X → Fin 2) : ℝ≥0∞)⁻¹ ^ 2) :=
    ENNReal.pow_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)) 2
  have hval : hashLaw (fun i (x : ↥X) => h i x) =
      ((Fintype.card (↥X → Fin 2) : ℝ≥0∞)⁻¹ ^ 2) := rfl
  rw [PMF.mem_support_iff, hval]
  exact ne_of_gt h2pos

/-- The specification on two keys, two slots and two hash functions. -/
private theorem spec : (hashingGraph X h).IsBipartiteWith (Set.range Sum.inl)
      (Set.range Sum.inr) ∧
    (∀ (x : ↥X) (y : Fin 2),
      (hashingGraph X h).Adj (.inl x) (.inr y) ↔ ∃ i, h i x = y) ∧
    ((∃ a : ↥X → Fin 2, IsAssignment X h a) ↔
      ∃ M : (hashingGraph X h).Subgraph,
        M.IsMatching ∧ ∀ x : ↥X, Sum.inl x ∈ M.support) ∧
    (∀ a : ↥X → Fin 2, IsAssignment X h a ↔
      ∃ M : (hashingGraph X h).Subgraph, M.IsMatching ∧
        ∀ x : ↥X, M.Adj (.inl x) (.inr (a x))) ∧
    (∀ (slots : Fin 2 → Option (Fin 3)) (k : Fin 3),
      (query h slots k).2 ≤ 2 ∧
      2 + 2 * (query h slots k).2 ≤ 3 * 2 ∧
      (delete h slots k).2 ≤ 4 * 2) ∧
    (∀ (a : ↥X → Fin 2) (slots : Fin 2 → Option (Fin 3)),
      IsAssignment X h a → Represents X a slots → ∀ k : Fin 3,
        ((query h slots k).1.isSome ↔ k ∈ X) ∧
        ∀ y : Fin 2, (delete h slots k).1 y =
          if slots y = some k then none else slots y) :=
  dAryCuckooHashing_specification X 2 2 keys_card
    slots_card 1 load_factor 2 arity hashLaw independent_uniform h sample

/-- The two-key hashing graph is bipartite. -/
example : (hashingGraph X h).IsBipartiteWith (Set.range Sum.inl)
    (Set.range Sum.inr) :=
  spec.1

/-- Every key is adjacent to slot `0` via the first hash. -/
example (x₀ : ↥X) : (hashingGraph X h).Adj (.inl x₀) (.inr 0) :=
  (spec.2.1 x₀ 0).mpr ⟨0, rfl⟩

/-- Adjacency to slot `0` exhibits a hash witness. -/
example (x₀ : ↥X) : ∃ i, h i x₀ = 0 :=
  (spec.2.1 x₀ 0).mp ((spec.2.1 x₀ 0).mpr ⟨0, rfl⟩)

/-- The two keys admit a saturating matching. -/
example : ∃ M : (hashingGraph X h).Subgraph,
    M.IsMatching ∧ ∀ x : ↥X, Sum.inl x ∈ M.support :=
  spec.2.2.1.mp ⟨a, ha⟩

/-- A saturating matching gives back an assignment. -/
example (M : (hashingGraph X h).Subgraph) (hM : M.IsMatching)
    (hsat : ∀ x : ↥X, Sum.inl x ∈ M.support) :
    ∃ a : ↥X → Fin 2, IsAssignment X h a :=
  spec.2.2.1.mpr ⟨M, hM, hsat⟩

/-- The identity assignment is realized by a matching. -/
example : ∃ M : (hashingGraph X h).Subgraph, M.IsMatching ∧
    ∀ x : ↥X, M.Adj (.inl x) (.inr (a x)) :=
  (spec.2.2.2.1 a).mp ha

/-- A matching through the assigned slots is a valid assignment. -/
example (M : (hashingGraph X h).Subgraph) (hM : M.IsMatching)
    (hadjM : ∀ x : ↥X, M.Adj (.inl x) (.inr (a x))) : IsAssignment X h a :=
  (spec.2.2.2.1 a).mpr ⟨M, hM, hadjM⟩

/-- Querying the stored key `0` examines one slot. -/
example : (query h slots 0).2 = 1 := rfl

/-- Querying the missing key `2` scans both slots. -/
example : (query h slots 2).2 = 2 := rfl

/-- Querying the stored key `0` finds slot `0`. -/
example : (query h slots 0).1 = some 0 := rfl

/-- Querying the missing key `2` finds nothing. -/
example : (query h slots 2).1 = none := rfl

/-- Examinations stay within the number of hashes. -/
example : (query h slots 0).2 ≤ 2 := (spec.2.2.2.2.1 slots 0).1

/-- The charged query cost is at most three times the number of hash functions. -/
example : 2 + 2 * (query h slots 2).2 ≤ 3 * 2 := (spec.2.2.2.2.1 slots 2).2.1

/-- The charged deletion cost is at most four times the number of hash functions. -/
example : (delete h slots 0).2 ≤ 4 * 2 := (spec.2.2.2.2.1 slots 0).2.2

/-- Query finds the stored key `0`. -/
example : (query h slots 0).1.isSome :=
  (spec.2.2.2.2.2 a slots ha hreps 0).1.mpr (by decide)

/-- Query misses the absent key `2`. -/
example : ¬ (query h slots 2).1.isSome :=
  fun hs => absurd ((spec.2.2.2.2.2 a slots ha hreps 2).1.mp hs) (by decide)

/-- Deleting the stored key `0` clears slot `0`. -/
example : (delete h slots 0).1 0 = none := by
  have hdel := (spec.2.2.2.2.2 a slots ha hreps 0).2 0
  have h0 : slots (0 : Fin 2) = some (0 : Fin 3) := rfl
  simp [hdel, h0]

/-- Deleting the absent key `2` keeps slot `0`. -/
example : (delete h slots 2).1 0 = some 0 := by
  have hdel := (spec.2.2.2.2.2 a slots ha hreps 2).2 0
  have h0 : slots (0 : Fin 2) = some (0 : Fin 3) := rfl
  simp [hdel, h0]

/-- Two keys in a five-element universe. -/
private def X₂ : Finset (Fin 5) := {0, 1}

/-- Hash functions adding the index to the key, modulo four. -/
private def h₂ : Fin 3 → Fin 5 → Fin 4 := fun i k => ⟨(k.val + i.val) % 4, by omega⟩

/-- Key `0` takes its second candidate, key `1` its third. -/
private def a₂ : ↥X₂ → Fin 4 := fun x => if x.val = 0 then 1 else 3

/-- Slots holding exactly the two keys. -/
private def slots₂ : Fin 4 → Option (Fin 5) :=
  fun y => if y = 1 then some 0 else if y = 3 then some 1 else none

private theorem keys_card₂ : X₂.card = 2 := by decide

private theorem slots_card₂ : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4

private theorem load_factor₂ : ((1 : ℝ) / 2) = (2 : ℝ) / 4 := by norm_num

private theorem arity₂ : 2 ≤ 3 := by decide

/-- The second-third-candidate assignment is valid. -/
private theorem ha₂ : IsAssignment X₂ h₂ a₂ := by
  unfold IsAssignment
  decide

/-- The slots hold exactly the assigned keys. -/
private theorem hreps₂ : Represents X₂ a₂ slots₂ := by
  unfold Represents
  decide

/-- The space of hash restrictions is nonempty. -/
private theorem hashCard_pos₂ : 0 < Fintype.card (↥X₂ → Fin 4) := Fintype.card_pos

/-- The joint law has one dimension per hash function. -/
private theorem hashCard₂ : Fintype.card (Fin 3 → ↥X₂ → Fin 4) =
    Fintype.card (↥X₂ → Fin 4) ^ 3 := by
  rw [Fintype.card_pi]
  simp [Finset.prod_const, Finset.card_univ]

/-- The uniform weights sum to one. -/
private theorem hashSum₂ : ∑ _ : Fin 3 → ↥X₂ → Fin 4,
    ((Fintype.card (↥X₂ → Fin 4) : ℝ≥0∞)⁻¹ ^ 3) = 1 := by
  have hne : ((Fintype.card (↥X₂ → Fin 4) : ℕ) : ℝ≥0∞) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr hashCard_pos₂)
  rw [Finset.sum_const, Finset.card_univ, hashCard₂, nsmul_eq_mul, Nat.cast_pow,
    ← mul_pow, ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _), one_pow]

/-- The uniform law over hash restrictions. -/
private noncomputable def hashLaw₂ : PMF (Fin 3 → ↥X₂ → Fin 4) :=
  PMF.ofFintype (fun _ => (Fintype.card (↥X₂ → Fin 4) : ℝ≥0∞)⁻¹ ^ 3) hashSum₂

private theorem independent_uniform₂ : ∀ f : Fin 3 → ↥X₂ → Fin 4,
    hashLaw₂ f = (Fintype.card (↥X₂ → Fin 4) : ℝ≥0∞)⁻¹ ^ 3 :=
  fun _ => rfl

private theorem sample₂ : (fun i (x : ↥X₂) => h₂ i x) ∈ hashLaw₂.support := by
  have h3pos : 0 < ((Fintype.card (↥X₂ → Fin 4) : ℝ≥0∞)⁻¹ ^ 3) :=
    ENNReal.pow_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)) 3
  have hval : hashLaw₂ (fun i (x : ↥X₂) => h₂ i x) =
      ((Fintype.card (↥X₂ → Fin 4) : ℝ≥0∞)⁻¹ ^ 3) := rfl
  rw [PMF.mem_support_iff, hval]
  exact ne_of_gt h3pos

/-- The specification on two keys, four slots and three hash functions. -/
private theorem spec₂ : (hashingGraph X₂ h₂).IsBipartiteWith (Set.range Sum.inl)
      (Set.range Sum.inr) ∧
    (∀ (x : ↥X₂) (y : Fin 4),
      (hashingGraph X₂ h₂).Adj (.inl x) (.inr y) ↔ ∃ i, h₂ i x = y) ∧
    ((∃ a : ↥X₂ → Fin 4, IsAssignment X₂ h₂ a) ↔
      ∃ M : (hashingGraph X₂ h₂).Subgraph,
        M.IsMatching ∧ ∀ x : ↥X₂, Sum.inl x ∈ M.support) ∧
    (∀ a : ↥X₂ → Fin 4, IsAssignment X₂ h₂ a ↔
      ∃ M : (hashingGraph X₂ h₂).Subgraph, M.IsMatching ∧
        ∀ x : ↥X₂, M.Adj (.inl x) (.inr (a x))) ∧
    (∀ (slots : Fin 4 → Option (Fin 5)) (k : Fin 5),
      (query h₂ slots k).2 ≤ 3 ∧
      3 + 2 * (query h₂ slots k).2 ≤ 3 * 3 ∧
      (delete h₂ slots k).2 ≤ 4 * 3) ∧
    (∀ (a : ↥X₂ → Fin 4) (slots : Fin 4 → Option (Fin 5)),
      IsAssignment X₂ h₂ a → Represents X₂ a slots → ∀ k : Fin 5,
        ((query h₂ slots k).1.isSome ↔ k ∈ X₂) ∧
        ∀ y : Fin 4, (delete h₂ slots k).1 y =
          if slots y = some k then none else slots y) :=
  dAryCuckooHashing_specification X₂ 2 4 keys_card₂
    slots_card₂ (1/2) load_factor₂ 3 arity₂ hashLaw₂ independent_uniform₂ h₂ sample₂

/-- The key-dependent hashing graph is bipartite. -/
example : (hashingGraph X₂ h₂).IsBipartiteWith (Set.range Sum.inl)
    (Set.range Sum.inr) :=
  spec₂.1

/-- Key `0` is adjacent to slot `1` via its second hash. -/
example (x₀ : ↥X₂) (hx : (x₀ : Fin 5) = 0) :
    (hashingGraph X₂ h₂).Adj (.inl x₀) (.inr 1) :=
  (spec₂.2.1 x₀ 1).mpr ⟨1, by rw [hx]; decide⟩

/-- Key `0` is not adjacent to slot `3`, which none of its hashes select. -/
example (x₀ : ↥X₂) (hx : (x₀ : Fin 5) = 0) :
    ¬ (hashingGraph X₂ h₂).Adj (.inl x₀) (.inr 3) := by
  rw [(spec₂.2.1 x₀ 3), hx]
  decide

/-- The two keys admit a saturating matching. -/
example : ∃ M : (hashingGraph X₂ h₂).Subgraph,
    M.IsMatching ∧ ∀ x : ↥X₂, Sum.inl x ∈ M.support :=
  spec₂.2.2.1.mp ⟨a₂, ha₂⟩

/-- A saturating matching gives back an assignment. -/
example (M : (hashingGraph X₂ h₂).Subgraph) (hM : M.IsMatching)
    (hsat : ∀ x : ↥X₂, Sum.inl x ∈ M.support) :
    ∃ a : ↥X₂ → Fin 4, IsAssignment X₂ h₂ a :=
  spec₂.2.2.1.mpr ⟨M, hM, hsat⟩

/-- The second-third-candidate assignment is realized by a matching. -/
example : ∃ M : (hashingGraph X₂ h₂).Subgraph, M.IsMatching ∧
    ∀ x : ↥X₂, M.Adj (.inl x) (.inr (a₂ x)) :=
  (spec₂.2.2.2.1 a₂).mp ha₂

/-- A matching through the assigned slots is a valid assignment. -/
example (M : (hashingGraph X₂ h₂).Subgraph) (hM : M.IsMatching)
    (hadjM : ∀ x : ↥X₂, M.Adj (.inl x) (.inr (a₂ x))) : IsAssignment X₂ h₂ a₂ :=
  (spec₂.2.2.2.1 a₂).mpr ⟨M, hM, hadjM⟩

/-- Querying the stored key `0` in its second candidate examines two slots. -/
example : (query h₂ slots₂ 0).2 = 2 := rfl

/-- Querying the stored key `1` in its third candidate examines three slots. -/
example : (query h₂ slots₂ 1).2 = 3 := rfl

/-- Querying the missing key `4` scans all three candidates. -/
example : (query h₂ slots₂ 4).2 = 3 := rfl

/-- Querying the stored key `0` finds slot `1`. -/
example : (query h₂ slots₂ 0).1 = some 1 := rfl

/-- Querying the stored key `1` finds slot `3`. -/
example : (query h₂ slots₂ 1).1 = some 3 := rfl

/-- Querying the missing key `4` finds nothing. -/
example : (query h₂ slots₂ 4).1 = none := rfl

/-- Examinations stay within the number of hashes. -/
example : (query h₂ slots₂ 1).2 ≤ 3 := (spec₂.2.2.2.2.1 slots₂ 1).1

/-- The charged query cost is at most three times the number of hash functions. -/
example : 3 + 2 * (query h₂ slots₂ 4).2 ≤ 3 * 3 := (spec₂.2.2.2.2.1 slots₂ 4).2.1

/-- The charged deletion cost is at most four times the number of hash functions. -/
example : (delete h₂ slots₂ 0).2 ≤ 4 * 3 := (spec₂.2.2.2.2.1 slots₂ 0).2.2

/-- Query finds the stored key `1`. -/
example : (query h₂ slots₂ 1).1.isSome :=
  (spec₂.2.2.2.2.2 a₂ slots₂ ha₂ hreps₂ 1).1.mpr (by decide)

/-- Query misses the absent key `4`. -/
example : ¬ (query h₂ slots₂ 4).1.isSome :=
  fun hs => absurd ((spec₂.2.2.2.2.2 a₂ slots₂ ha₂ hreps₂ 4).1.mp hs) (by decide)

/-- Deleting the stored key `0` clears slot `1`. -/
example : (delete h₂ slots₂ 0).1 1 = none := by
  have hdel := (spec₂.2.2.2.2.2 a₂ slots₂ ha₂ hreps₂ 0).2 1
  have h1 : slots₂ (1 : Fin 4) = some (0 : Fin 5) := rfl
  simp [hdel, h1]

/-- Deleting the stored key `0` keeps slot `3`. -/
example : (delete h₂ slots₂ 0).1 3 = some 1 := by
  have hdel := (spec₂.2.2.2.2.2 a₂ slots₂ ha₂ hreps₂ 0).2 3
  have h3 : slots₂ (3 : Fin 4) = some (1 : Fin 5) := rfl
  simp [hdel, h3]

/-- Deleting the stored key `0` keeps the empty slot `2`. -/
example : (delete h₂ slots₂ 0).1 2 = none := by
  have hdel := (spec₂.2.2.2.2.2 a₂ slots₂ ha₂ hreps₂ 0).2 2
  have h2 : slots₂ (2 : Fin 4) = none := rfl
  simp [hdel, h2]

/-- Deleting the stored key `0` keeps the empty slot `0`. -/
example : (delete h₂ slots₂ 0).1 0 = none := by
  have hdel := (spec₂.2.2.2.2.2 a₂ slots₂ ha₂ hreps₂ 0).2 0
  have h0 : slots₂ (0 : Fin 4) = none := rfl
  simp [hdel, h0]

end CSLibExtTest.ComputerScience.DAryCuckooHashing
