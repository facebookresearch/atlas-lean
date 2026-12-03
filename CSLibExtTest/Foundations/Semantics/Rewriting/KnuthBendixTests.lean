/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.StringRewriting
public import CSLibExt.Foundations.Semantics.Rewriting.KnuthBendix

@[expose] public section

/-!
# Tests for string rewriting, the weighted lexicographic order and critical pairs
-/

set_option autoImplicit false

open Cslib.StringRewriting Relation

namespace CSLibExtTest.Foundations.Semantics.Rewriting.KnuthBendix

/-! ### The weighted lexicographic order, with unit weights on `Fin 2` and `1 ≻ 0` -/

/-- Words of equal weight compare at the first position where they differ. -/
example : WeightedLexGT (fun _ : Fin 2 => (1 : ℝ)) (· > ·) [0, 1] [0, 0] :=
  Or.inr ⟨by norm_num, [0], [], [], 1, 0, rfl, rfl, by decide⟩

/-- A heavier word is greater, whatever its letters. -/
example : WeightedLexGT (fun _ : Fin 2 => (1 : ℝ)) (· > ·) [0, 0] [1] :=
  Or.inl (by norm_num)

/-- No word is greater than itself. -/
example : ¬ WeightedLexGT (fun _ : Fin 2 => (1 : ℝ)) (· > ·) [1, 0] [1, 0] := by
  have := weightedLexGT_isStrictTotalOrder (r := ((· > ·) : Fin 2 → Fin 2 → Prop))
    (fun _ => one_pos)
  exact irrefl_of _ _

/-- The order is well-founded. -/
example : WellFounded (Function.swap (WeightedLexGT (fun _ : Fin 2 => (1 : ℝ)) (· > ·))) :=
  weightedLexGT_wellFounded fun _ => one_pos

/-! ### A left side inside another

The rules `abc → d` and `b → e`, with the letters `a, b, c, d, e` numbered `0, …, 4`. -/

/-- The rules `abc → d` and `b → e`. -/
def R₀ : Set (List (Fin 5) × List (Fin 5)) := {([0, 1, 2], [3]), ([1], [4])}

/-- Both rules decrease in the weighted lexicographic order with weight `2` on `b` and `1` on
the other letters, so the system terminates. -/
theorem terminating_R₀ : Terminating (Step R₀) := by
  refine terminating_of_forall_weightedLexGT (ω := fun a => if a = 1 then 2 else 1)
    (r := (· > ·)) (fun a => by split_ifs <;> norm_num) ?_
  intro l r h
  simp only [R₀, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> left <;> norm_num

/-- Each critical pair of a nonempty suffix of a left side that is a prefix of a left side
consists of two equal words. -/
theorem overlap_eq {x a y r₁ r₂ : List (Fin 5)} (h₁ : (x ++ a, r₁) ∈ R₀)
    (h₂ : (a ++ y, r₂) ∈ R₀) (ha : a ≠ []) : r₁ ++ y = x ++ r₂ := by
  simp only [R₀, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
  rcases h₁ with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ <;> rcases h₂ with ⟨h₂, rfl⟩ | ⟨h₂, rfl⟩ <;>
    simp only [List.append_eq_cons_iff, List.cons_eq_append_iff, List.nil_eq_append_iff]
      at h₁ h₂ <;> aesop

/-- A word without the letter `b` is irreducible. -/
theorem normal_of_not_mem {w : List (Fin 5)} (h : (1 : Fin 5) ∉ w) : Normal (Step R₀) w := by
  rintro ⟨v, hv⟩
  obtain ⟨x, l, r, y, hl, rfl, -⟩ := step_iff.1 hv
  simp only [R₀, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hl
  rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at h

/-- `abc` rewrites to the irreducible words `d` and `aec`, so the system is not confluent:
the critical pairs of overlaps alone do not decide confluence. -/
theorem not_confluent_R₀ : ¬ Confluent (Step R₀) := by
  intro hc
  have h₁ : Step R₀ [0, 1, 2] [3] := Step.of_mem (by simp [R₀])
  have h₂ : Step R₀ [0, 1, 2] [0, 4, 2] := by
    simpa using Step.mk (R := R₀) (l := [1]) (r := [4]) [0] [2] (by simp [R₀])
  obtain ⟨w, hw₁, hw₂⟩ := hc (.single h₁) (.single h₂)
  have e₁ := (normal_of_not_mem (w := [3]) (by decide)).reflTransGen_eq hw₁
  have e₂ := (normal_of_not_mem (w := [0, 4, 2]) (by decide)).reflTransGen_eq hw₂
  exact absurd (e₁.trans e₂.symm) (by decide)

/-- The critical pair of `b` inside `abc` is `(d, aec)`. -/
theorem criticalPair_d_aec : CriticalPair R₀ [3] [0, 4, 2] := by
  have hcp : CriticalPair R₀ [3] ([0] ++ [4] ++ [2]) :=
    .inclusion (x := [0]) (l := [1]) (y := [2]) (by simp [R₀]) (by simp [R₀])
  simpa using hcp

/-- The words `d` and `aec` have no common reduct, as the critical-pair lemma requires. -/
theorem not_join_d_aec : ¬ Join (ReflTransGen (Step R₀)) [3] [0, 4, 2] := by
  rintro ⟨w, hw₁, hw₂⟩
  have e₁ := (normal_of_not_mem (w := [3]) (by decide)).reflTransGen_eq hw₁
  have e₂ := (normal_of_not_mem (w := [0, 4, 2]) (by decide)).reflTransGen_eq hw₂
  exact absurd (e₁.trans e₂.symm) (by decide)

/-- A step of Knuth–Bendix completion resolves that pair by the rule `aec → d`, oriented by the
weighted lexicographic order of the weights above. -/
example : KnuthBendixStep (WeightedLexGT (fun a : Fin 5 => if a = 1 then (2 : ℝ) else 1) (· > ·))
    R₀ (insert ([0, 4, 2], [3]) R₀) :=
  .mk criticalPair_d_aec not_join_d_aec (Or.inr ⟨.refl, .refl⟩) (Or.inl (by norm_num))

/-- For a finite list of rules, `Step` is the one-step relation of
`Cslib.Decidability.Rewriting`. -/
theorem step_setOf_mem_iff {α : Type*} (L : List (List α × List α)) {u v : List α} :
    Step {p | p ∈ L} u v ↔ Cslib.Decidability.Rewriting.Step L u v := by
  constructor
  · rintro ⟨x, y, h⟩
    exact .mk x y h
  · rintro ⟨x, y, h⟩
    exact .mk x y h

/-- For instance, with the one rule `0 → 1` over `ℕ`. -/
example : Step {p | p ∈ [([0], [1])]} ([0] : List ℕ) [1] ↔
    Cslib.Decidability.Rewriting.Step [([0], [1])] [0] [1] :=
  step_setOf_mem_iff _

end CSLibExtTest.Foundations.Semantics.Rewriting.KnuthBendix
