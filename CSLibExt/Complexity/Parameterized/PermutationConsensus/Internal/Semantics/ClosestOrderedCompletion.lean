/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestGaps
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestAssignment
public import Mathlib.Data.Fin.Basic

/-! # Closest Ordered Completion -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv

private lemma completion_length {limit lo : ℕ} {p : List (Option ℕ)} {q : List ℕ}
    (h : IncreasingCompletion limit p q lo) : q.length = p.length := by
  induction p generalizing q lo with
  | nil => cases q <;> first | rfl | exact False.elim h
  | cons a as ih =>
    cases q with
    | nil => exact False.elim h
    | cons a' as' =>
      have he := ih h.2.2.2
      simpa only [List.length_cons] using congrArg (· + 1) he

private lemma completion_ofFn_iff {n limit lo : ℕ}
    (p : Fin n → Option ℕ) (q : Fin n → ℕ) :
    IncreasingCompletion limit (List.ofFn p) (List.ofFn q) lo ↔
      (∀ i, lo ≤ q i) ∧ (∀ i, q i < limit) ∧ (∀ i a, p i = some a → q i = a) ∧
        StrictMono q := by
  induction n generalizing lo with
  | zero =>
    simp only [List.ofFn_zero, IncreasingCompletion]
    exact ⟨fun _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun {i} => i.elim0⟩, fun _ => trivial⟩
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, IncreasingCompletion, ih]
    constructor
    · rintro ⟨hlo, hl, hp, hlo', hl', hp', hmono⟩
      refine ⟨Fin.cases hlo (fun i => by have h := hlo' i; omega), Fin.cases hl hl',
        Fin.cases hp hp', ?_⟩
      intro i j hij
      refine Fin.cases ?_ (fun i => ?_) i hij
      · intro h
        refine Fin.cases ?_ (fun j _ => ?_) j h
        · exact fun h => (lt_irrefl _ h).elim
        · have h' := hlo' j
          omega
      · intro h
        refine Fin.cases ?_ (fun j h => hmono (Fin.succ_lt_succ_iff.mp h)) j h
        exact fun h => (Fin.not_lt_zero _ h).elim
    · rintro ⟨hlo, hl, hp, hmono⟩
      exact ⟨hlo 0, hl 0, hp 0, fun i => hmono (show (0 : Fin (n+1)) < i.succ by
        change 0 < i.val + 1; omega), fun i => hl i.succ,
        fun i => hp i.succ, fun {_ _} h => hmono (Fin.succ_lt_succ_iff.mpr h)⟩

def partialValues {n k : ℕ} (p : Fin k → Option (Fin n)) : List (Option ℕ) :=
  List.ofFn fun i => (p i).map Fin.val

lemma canComplete_ordered_iff {n k : ℕ} (p : Fin k → Option (Fin n)) :
    (fillIncreasing n (partialValues p) 0).isSome ↔
      ∃ e : Fin k ↪o Fin n, Compatible p e.toEmbedding := by
  rw [fillIncreasing_isSome_iff]
  constructor
  · rintro ⟨rs, h⟩
    have hlen : rs.length = k := (completion_length h).trans List.length_ofFn
    let q (i : Fin k) : ℕ := rs[i.val]'(by rw [hlen]; exact i.isLt)
    have hq : List.ofFn q = rs := by
      apply List.ext_getElem (by rw [List.length_ofFn, hlen])
      intro i hi hj
      simp only [List.getElem_ofFn, q]
    rw [← hq, partialValues, completion_ofFn_iff] at h
    let f (i : Fin k) : Fin n := ⟨q i, h.2.1 i⟩
    let e : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono f (fun {_ _} hh => h.2.2.2 hh)
    refine ⟨e, ?_⟩
    intro i a hi
    apply Fin.ext
    exact h.2.2.1 i a.val (by rw [hi, Option.map_some])
  · rintro ⟨e,h⟩
    refine ⟨List.ofFn fun i => (e i).val, ?_⟩
    rw [partialValues, completion_ofFn_iff]
    refine ⟨fun _ => Nat.zero_le _, fun i => (e i).isLt, ?_, fun {_ _} hi => e.strictMono hi⟩
    intro i a hi
    cases hp : p i with
    | none => rw [hp] at hi; cases hi
    | some b =>
      have he : b.val = a := Option.some.inj (by simpa only [hp, Option.map_some] using hi)
      exact (congrArg Fin.val (h i b hp)).trans he

end Cslib.Complexity.PermutationConsensus.ClosestSearch
