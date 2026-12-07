/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.TreeIteration

namespace TreeIterationTest

open TreeIteration

private abbrev Symbols (_ : ℕ) := Unit

private def allTrue {n : ℕ} (_ : Symbols n) (letters : Fin n → Bool) : Prop :=
  ∀ i, letters i = true

example : Child [false] [false, true] := ⟨true, rfl⟩

example : ¬ Child ([] : List Bool) [false, true] := by
  rintro ⟨a, h⟩
  simp at h

example : realize allTrue (RelationSymbol.alphabet (strong := false) (sync := false) (n := 2) ())
    (fun _ ↦ [false, true]) :=
  ⟨[false], fun _ ↦ true, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def uneven (i : Fin 2) : List Bool := if i = 0 then [true] else [false, true]

example : ¬ LiftRelation (fun _ : Fin 2 → Bool ↦ True) uneven := by
  intro h
  have hlevel := equalLevel_of_liftRelation h 0 1
  simp [EqualLevel, uneven] at hlevel

example : realize allTrue (RelationSymbol.clone (sync := false)) (fun _ ↦ [false, true, true]) :=
  ⟨[false], true, rfl⟩

example : ¬ Clone ([true] : List Bool) := by
  rintro ⟨p, a, h⟩
  have hlen := congrArg List.length h
  simp at hlen

private def distinctParents (i : Fin 2) : List Bool :=
  if i = 0 then [false, true] else [true, true]

example : ¬ LiftRelation (fun _ : Fin 2 → Bool ↦ True) distinctParents := by
  rintro ⟨p, letters, hwords, _⟩
  have h₀ : [false, true] = p ++ [letters 0] := hwords 0
  have h₁ : [true, true] = p ++ [letters 1] := hwords 1
  cases p with
  | nil => simp at h₀
  | cons a rest =>
    have ha : false = a := (List.cons.inj h₀).1
    have hb : true = a := (List.cons.inj h₁).1
    exact Bool.noConfusion (ha.trans hb.symm)

example : realize allTrue (RelationSymbol.equalLevel (strong := false)) distinctParents := rfl

example : [false] ∈ level (α := Bool) 1 := rfl

example : [false, true] ∈ children [false] := ⟨true, rfl⟩

private def allFalse : Set (List Bool) := {w | ∀ b ∈ w, b = false}

private theorem replicate_prefix {m n : ℕ} (h : m ≤ n) :
    List.replicate m false <+: List.replicate n false :=
  ⟨List.replicate (n - m) false, by rw [← List.replicate_add, Nat.add_sub_cancel' h]⟩

private theorem mem_allFalse {w : List Bool} : w ∈ allFalse ↔ w = List.replicate w.length false :=
  ⟨fun h ↦ List.eq_replicate_iff.2 ⟨rfl, h⟩,
    fun h b hb ↦ by rw [h] at hb; exact List.eq_of_mem_replicate hb⟩

private theorem allFalse_path : IsPath allFalse := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv _
    rw [mem_allFalse] at hu hv
    rcases le_total u.length v.length with h | h
    · left
      rw [hu, hv]
      exact replicate_prefix h
    · right
      rw [hu, hv]
      exact replicate_prefix h
  · intro Q hQ hPQ
    apply Set.Subset.antisymm hPQ
    intro v hv
    let w := List.replicate v.length false
    have hw : w ∈ allFalse := fun _ hb ↦ List.eq_of_mem_replicate hb
    have hlen : v.length = w.length := by simp [w]
    by_cases he : v = w
    · rwa [he]
    · rcases hQ hv (hPQ hw) he with h | h
      · rwa [h.eq_of_length hlen]
      · rwa [← h.eq_of_length hlen.symm]

-- The root belongs to a path, but it is not itself a maximal chain.
example : IsChainSet ({[]} : Set (List Bool)) ∧ ¬ IsPath ({[]} : Set (List Bool)) := by
  refine ⟨⟨allFalse, allFalse_path, by simp [allFalse]⟩, ?_⟩
  intro h
  let Q : Set (List Bool) := {[], [false]}
  have hQ : IsChain List.IsPrefix Q := by
    intro u hu v hv _
    simp only [Q, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
  have hEq := h.2 hQ (by simp [Q])
  have hMem : [false] ∈ Q := by simp [Q]
  rw [← hEq] at hMem
  simp at hMem

end TreeIterationTest
