/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.LocalTest
public import CSLibExt.Logics.Propositional.CNF.Semantics
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace LocalTestWanted

open Finset
open scoped BigOperators

open Cslib.Logic.LegacyPL

private noncomputable def bans {R : Type*} (T : LocalTest ℕ Bool R (Fin 3)) (r : R) :
    List (Fin 3 → Bool) := (univ.filter (fun a => !(T.decision r a))).toList
private def block {R : Type*} (T : LocalTest ℕ Bool R (Fin 3)) (r : R)
    (a : Fin 3 → Bool) : CNFClause :=
  List.ofFn fun i => (T.query (r, i),!(a i))
private def failed (v : ℕ → Bool) (C : CNFClause) : Bool := !(C.any fun t => v t.1 == t.2)
private lemma fails {R : Type*} (T : LocalTest ℕ Bool R (Fin 3)) (r : R) (a : Fin 3 → Bool)
    (v : ℕ → Bool) : failed v (block T r a) = true ↔ a = fun i => v (T.query (r, i)) := by
  have ff : failed v (block T r a) = true ↔
      (block T r a).any (fun t => v t.1 == t.2) = false := Iff.of_eq (Bool.not_eq_true' _)
  rw [ff,List.any_eq_false]
  constructor
  · intro h; funext i
    have neq := h _ (List.mem_ofFn.mpr ⟨i,rfl⟩ : (T.query (r, i),!(a i)) ∈ block T r a)
    change ¬ (v (T.query (r, i)) == !(a i)) = true at neq
    cases u : v (T.query (r, i)) <;> cases e : a i <;> simp_all
  · rintro rfl q h; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    change ¬ (v (T.query (r, i)) == !(v (T.query (r, i)))) = true
    cases v (T.query (r, i)) <;> decide
private lemma list_filter_count {I : Type*} (F : Finset I) (q : I → Bool) :
    (F.toList.filter q).length = (F.filter (fun i => q i)).card := by
  classical
  rw [← List.toFinset_card_of_nodup (F.nodup_toList.filter q),List.toFinset_filter,toList_toFinset]

/-- **Turning a three-query verifier into exact three-literal clauses.** For each seed from
a finite family, a Boolean proof verifier queries three
distinct positions, then applies an arbitrary predicate to those three answers. There is a
CNF with at most eight clauses per seed, each containing literals on three distinct variables
and no auxiliary variables. For every proof assignment the number of clauses it violates is
exactly the number of seeds that reject it. Consequently, when some seed rejects, the fraction
of failed clauses is at least one eighth of the rejection probability under a uniform seed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, The proof of Theorem 7.35, p. 189, uses three-literal constraints; Exercise
7.12, p. 197, asks for a three-query PCPP conversion. The direct finite encoding of each
three-bit predicate with no auxiliary variables, at most eight clauses and the exact violation
count is proved here. -/
theorem three_probe_clause_compilation {R : Type*} [Fintype R]
    (T : LocalTest ℕ Bool R (Fin 3))
    (distinct : ∀ r, Function.Injective (fun i => T.query (r, i))) :
    ∃ φ : CNF, φ.length ≤ 8 * Fintype.card R ∧
      (∀ C ∈ φ, C.length = 3 ∧ (C.map Prod.fst).Nodup) ∧
      ∀ v : ℕ → Bool, (φ.filter fun C => !(C.any fun t => v t.1 == t.2)).length =
        (univ.filter fun r => !(T.decision r (fun i => v (T.query (r, i))))).card := by
  classical
  let gadget r := (bans T r).map (block T r)
  let seeds := (univ : Finset R).toList
  have len (r) : (gadget r).length ≤ 8 := by
    simp only [gadget,List.length_map,bans,length_toList]; apply (card_filter_le ..).trans_eq
    simp
  have score (r) (v : ℕ → Bool) : ((gadget r).filter (failed v)).length =
      if T.decision r (fun i => v (T.query (r, i))) then 0 else 1 := by
    rw [← List.countP_eq_length_filter,List.countP_map]; let ans := fun i => v (T.query (r, i))
    have eq : (failed v ∘ block T r) = fun a => decide (a = ans) := by
      funext a; apply Bool.eq_iff_iff.mpr; simpa [ans] using fails T r a v
    rw [eq,List.countP_eq_length_filter]; dsimp only [bans]; rw [list_filter_count]
    cases h : T.decision r ans <;> simp [filter_eq',ans] at h ⊢ <;> simp [h]
  have iter (l : List R) : (l.flatMap gadget).length ≤ 8*l.length ∧
      ∀ v, ((l.flatMap gadget).filter (failed v)).length =
        (l.filter fun r => !(T.decision r (fun i => v (T.query (r, i))))).length := by
    induction l with
    | nil => simp
    | cons r l ih =>
      constructor
      · simp only [List.flatMap_cons,List.length_append,List.length_cons]; have := len r; omega
      · intro v; simp only [List.flatMap_cons,List.filter_append,List.length_append,score,ih.2]
        cases h : T.decision r (fun i => v (T.query (r, i))) <;> simp [h,Nat.add_comm]
  refine ⟨seeds.flatMap gadget,(iter seeds).1.trans_eq (by simp [seeds]),?_,?_⟩
  · intro C h; obtain ⟨r,_,h'⟩ := List.mem_flatMap.mp h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h'
    constructor
    · simp [block]
    · rw [block,List.map_ofFn]; exact List.nodup_ofFn_ofInjective (distinct r)
  · intro v; rw [show (fun C : CNFClause => !(C.any fun t => v t.1 == t.2)) = failed v from rfl,
      (iter seeds).2]; exact list_filter_count ..

end LocalTestWanted
