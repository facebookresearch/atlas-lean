/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.AllPairsAttractorControl
import Mathlib.Data.Fintype.Pi

/-!
# The four-variable network of Baudin, Paul, Su and Pang, Examples 1 and 2

Compute the strong basins from the update rules rather than assuming Table 2. The three
fixed points are `0000`, `0011`, `1111`; coordinates below are numbered from zero.
-/

namespace BooleanNetworkControl.ExampleTwo

open WantedExt.Biology.AttractorsReachabilityWanted (forwardReachable)

private abbrev State := Fin 4 → Bool
private abbrev Nodes := Finset (Fin 4)

private def rule (s : State) (i : Fin 4) : Bool :=
  if i < 2 then s 0 else s 0 || (s 1 && s 3) || s 2

private def point (j : Fin 3) (i : Fin 4) : Bool := decide (j = 2 ∨ j = 1 ∧ 2 ≤ i)

private def move (s : State) (i : Fin 4) : State := Function.update s i (rule s i)

-- The reachability certificate: the set of fixed points still reachable from a state.
private def possible (j : Fin 3) (s : State) : Bool :=
  if j = 2 then s 0 else !s 0 && (if j = 0 then !s 2 else s 2 || (s 1 && s 3))

private def distance (j : Fin 3) (s : State) : ℕ :=
  (Finset.univ.filter fun i => s i ≠ point j i).card

private theorem backwards : ∀ (j : Fin 3) (s : State) (i : Fin 4),
    possible j (move s i) = true → possible j s = true := by decide

private theorem descends : ∀ (j : Fin 3) (s : State), possible j s = true →
    s ≠ point j → ∃ i, possible j (move s i) = true ∧ distance j (move s i) < distance j s := by
  decide

private theorem reaches_of_possible (j : Fin 3) (s : State) (hs : possible j s = true) :
    Relation.ReflTransGen (asyncStep rule) s (point j) := by
  by_cases he : s = point j
  · subst s; exact .refl
  obtain ⟨i, hi, hlt⟩ := descends j s hs he
  exact (reaches_of_possible j (move s i) hi).head ⟨i, rfl⟩
termination_by distance j s

private theorem reaches_iff (j : Fin 3) (s : State) :
    Relation.ReflTransGen (asyncStep rule) s (point j) ↔ possible j s = true := by
  refine ⟨fun h => ?_, reaches_of_possible j s⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (by decide : ∀ k : Fin 3, possible k (point k) = true) j
  | head h _ ih => obtain ⟨i, rfl⟩ := h; exact backwards j _ i ih

private theorem fixed (j : Fin 3) {s : State}
    (h : Relation.ReflTransGen (asyncStep rule) (point j) s) : s = point j := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨i, rfl⟩ := h
    rw [ih]
    exact (by decide : ∀ (k : Fin 3) (i : Fin 4), move (point k) i = point k) j i

private def att (j : Fin 3) : Attractor rule :=
  ⟨{point j}, ⟨⟨_, rfl⟩, by
    rintro t (ht : t = point j)
    subst t
    ext s
    exact ⟨fixed j, fun (hs : s = point j) => hs ▸ Relation.ReflTransGen.refl⟩⟩⟩

private theorem att_val (j : Fin 3) : (att j).val = {point j} := rfl

private theorem distinct : Function.Injective att := by
  intro i j h
  have hp : point i = point j := Set.singleton_injective (congrArg Subtype.val h)
  exact (by decide : ∀ i j : Fin 3, point i = point j → i = j) i j hp

private theorem exhaustive : Function.Surjective att := by
  intro A
  obtain ⟨s, hs⟩ := A.property.1
  obtain ⟨j, hj⟩ := (by decide : ∀ t : State, ∃ k, possible k t = true) s
  have hp : point j ∈ A.val := by
    rw [← A.property.2 s hs]
    exact reaches_of_possible j s hj
  exact ⟨j, Subtype.ext (((att j).property.2 (point j) rfl).symm.trans (A.property.2 _ hp))⟩

private def basinBit (j : Fin 3) (s : State) : Bool :=
  if j = 2 then s 0 else !s 0 && (if j = 1 then s 2 else !s 2 && !(s 1 && s 3))

private theorem basin_iff (j : Fin 3) (s : State) : s ∈ strongBasin (att j) ↔
    basinBit j s = true := by
  have hreach (k : Fin 3) : (∃ t ∈ (att k).val, Relation.ReflTransGen (asyncStep rule) s t) ↔
      possible k s = true := by simp [att_val, reaches_iff]
  have bits : ∀ (k : Fin 3) (t : State), (possible k t = true ∧
      ∀ l, possible l t = true → l = k) ↔ basinBit k t = true := by decide
  rw [← bits]
  constructor
  · rintro ⟨h, hu⟩
    exact ⟨(hreach j).1 h, fun k hk => distinct (hu (att k) ((hreach k).2 hk))⟩
  · rintro ⟨h, hu⟩
    refine ⟨(hreach j).2 h, ?_⟩
    intro A hA
    obtain ⟨k, rfl⟩ := exhaustive A
    exact congrArg att (hu k ((hreach k).1 hA))

private abbrev allA : Set (Attractor rule) := Set.univ

private theorem allPairs_iff (p : Attractor rule → State → Prop) :
    (∀ A ∈ allA, ∀ B ∈ allA, A ≠ B → ∀ s ∈ A.val, p B s) ↔
      ∀ i j : Fin 3, i ≠ j → p (att j) (point i) := by
  constructor
  · intro h i j hij
    exact h (att i) (Set.mem_univ _) (att j) (Set.mem_univ _) (fun e => hij (distinct e)) _ rfl
  · intro h A _ B _ hne s hs
    obtain ⟨i, rfl⟩ := exhaustive A
    obtain ⟨j, rfl⟩ := exhaustive B
    have he : s = point i := hs
    exact he ▸ h i j (fun e => hne (congrArg att e))

private theorem global_iff (C : Nodes) : IsAllPairsControl allA allA C ↔
    ∀ i j : Fin 3, i ≠ j → ∃ D ⊆ C, basinBit j (flip D (point i)) = true := by
  unfold IsAllPairsControl
  rw [allPairs_iff (fun B s => ∃ D ⊆ C, flip D s ∈ strongBasin B)]
  simp only [basin_iff]

private theorem block_iff (V C : Nodes) : IsBlockControl allA allA V C ↔
    C ⊆ V ∧ ∀ i j : Fin 3, i ≠ j → ∃ D ⊆ C, ∃ t : State, basinBit j t = true ∧
      ∀ a ∈ V, flip D (point i) a = t a := by
  unfold IsBlockControl
  rw [allPairs_iff (fun B s => ∃ D ⊆ C, ∃ t ∈ strongBasin B, ∀ a ∈ V, flip D s a = t a)]
  simp only [basin_iff]

-- Classify *all* feasible controls before minimizing their cardinalities.
private theorem global_class : ∀ C : Nodes, IsAllPairsControl allA allA C ↔
    {0, 1, 2} ⊆ C ∨ {0, 2, 3} ⊆ C := by
  simp only [global_iff]
  decide

set_option synthInstance.maxSize 4096 in
private theorem block_classes :
    (∀ C : Nodes, IsBlockControl allA allA {0, 1} C ↔ C ⊆ {0, 1} ∧ 0 ∈ C) ∧
    (∀ C : Nodes, IsBlockControl allA allA {2, 3} C ↔ C ⊆ {2, 3} ∧ 2 ∈ C) := by
  simp only [block_iff]
  decide

-- The two global minima and the unique minimum on each block (paper numbering: 1 through 4).
example : (∀ C : Nodes, MinimalFor (IsAllPairsControl allA allA) Finset.card C ↔
      C = {0, 1, 2} ∨ C = {0, 2, 3}) ∧
    (∀ C : Nodes, MinimalFor (IsBlockControl allA allA {0, 1}) Finset.card C ↔ C = {0}) ∧
    (∀ C : Nodes, MinimalFor (IsBlockControl allA allA {2, 3}) Finset.card C ↔ C = {2}) := by
  simp only [minimalFor_iff_forall_lt, global_class, block_classes.1, block_classes.2]
  decide

-- The union of block minima fails globally; a global minimum need not restrict to a block minimum.
example : ¬ IsAllPairsControl allA allA ({0} ∪ {2}) ∧
    ¬ MinimalFor (IsBlockControl allA allA {2, 3}) Finset.card ({0, 2, 3} ∩ {2, 3}) := by
  simp only [minimalFor_iff_forall_lt, global_class, block_classes.2]
  decide

-- Since coordinate 1 (index 0) copies itself, *every* state admits a constant trajectory.
-- Thus an unrestricted every-trajectory basin of a fixed point contains only the point.
example (s : State) : asyncStep rule s s := ⟨0, Function.update_eq_self 0 s⟩

-- With these singleton basins a perturbation must land at the target fixed point itself.
example : ∀ C : Nodes, (∀ i j : Fin 3, i ≠ j → ∃ D ⊆ C, flip D (point i) = point j) ↔
    C = Finset.univ := by decide

end BooleanNetworkControl.ExampleTwo
