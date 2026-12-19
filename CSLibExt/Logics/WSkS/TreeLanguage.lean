/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.WSkS.Predicates
public import CSLibExt.Computability.Automata.Tree.BottomUp
import Mathlib.Data.Finset.Union

/-!
# WSkS satisfaction on finite ranked trees

A ground term gives a tuple of finite sets of words: all positions, followed by one set of
positions for each symbol of the ranked alphabet. Pulling satisfaction back along this coding
gives the language of a formula on ground terms. As an application, a formula testing that a
symbol track is empty defines exactly the language of a one-state symbol-avoidance automaton.
This is a family of regular languages, not the general automata–logic correspondence.

## Reference

* H. Comon et al., [*Tree Automata Techniques and Applications*](https://inria.hal.science/hal-03367725),
  November 18, 2008, §1.1 (runs), §3.3.3 (coding of trees), and §3.3.6 (satisfaction on codes).
-/

@[expose] public section

namespace Cslib.Logic.WSkS

open FirstOrder
open Cslib.Automata
open Cslib.Unification.FirstOrderTerms (Symbol)

/-- The finite set of words addressing occurrences with a symbol satisfying `keep` in a ground
term. The root address is `[]`; an address in child `i` acquires `i` as its first letter, using
the given upper bound on symbol arities to view `i` as a direction of the full tree.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.3, p. 89
(positions and label fibers; a predicate on symbols selects any union of fibers). -/
noncomputable def positionsWhere {L : Language} {k : ℕ} (bound : ∀ {r}, L.Functions r → r ≤ k)
    (keep : Symbol L → Prop) : L.Term Empty → Finset (Node k)
  | .var e => nomatch e
  | .func f ts => by
    classical
    exact (if keep ⟨_, f⟩ then {[]} else ∅) ∪ Finset.univ.biUnion fun i =>
      (positionsWhere bound keep (ts i)).image (List.cons (i.castLE (bound f)))

/-- The selected positions of an application are empty exactly when its root is not selected
and every child also has no selected positions. This covers nullary symbols.

Sources: Derived here from the tree coding of Comon et al., *Tree Automata Techniques and
Applications* (2008), §3.3.3, p. 89. -/
theorem positionsWhere_func_eq_empty {L : Language} {k : ℕ} (bound : ∀ {r}, L.Functions r → r ≤ k)
    (keep : Symbol L → Prop) {r : ℕ} (f : L.Functions r) (ts : Fin r → L.Term Empty) :
    positionsWhere bound keep (.func f ts) = ∅ ↔
      ¬keep ⟨r, f⟩ ∧ ∀ i, positionsWhere bound keep (ts i) = ∅ := by
  classical
  have h {s : Finset (Node k)} : s = ∅ ↔ s ⊆ ∅ := ⟨fun e => e ▸ fun _ h => h,
    fun hs => Finset.Subset.antisymm hs (Finset.empty_subset _)⟩
  rw [positionsWhere]
  rw [Finset.union_eq_empty, h (s := Finset.univ.biUnion _), Finset.biUnion_subset]
  by_cases hf : keep ⟨r, f⟩ <;> simp [hf, ← h]

/-- The code of a ground term, with its ranked symbols enumerated by `symbols`. Track zero
contains all positions; track `i + 1` contains just the positions labelled by `symbols i`.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §3.3.3, p. 89,
“Coding of trees”. -/
noncomputable def treeCode {L : Language} {k m : ℕ} (bound : ∀ {r}, L.Functions r → r ≤ k)
    (symbols : Fin m ≃ Symbol L)
    (t : L.Term Empty) : Fin (m + 1) → Finset (Node k) :=
  Fin.cons (positionsWhere bound (fun _ => True) t)
    (fun i => positionsWhere bound (fun f => f = symbols i) t)

/-- The language of ground terms whose position-and-label code satisfies `φ` in the full
`k`-ary tree. The formula has no free node variables. Even at a finite coded term, bound node
variables range over *all* words, not just the positions of the term.

Sources: Comon et al., *Tree Automata Techniques and Applications* (2008), §§3.3.2–3 and
§3.3.6, Lemma 3.3.6 (interpretation on a term code). -/
def Formula.rankedTreeLanguage {L : Language} {k m : ℕ} (φ : Formula k 0 (m + 1))
    (bound : ∀ {r}, L.Functions r → r ≤ k)
    (symbols : Fin m ≃ Symbol L) : Set (L.Term Empty) :=
  {t | φ.Realize Fin.elim0 (treeCode bound symbols t)}

/-- A one-state bottom-up tree automaton with its unique state final. It has a transition for
every symbol except `b`, regardless of the (necessarily constant) tuple of child states.

Sources: Derived here using the bottom-up automata of Comon et al., *Tree Automata Techniques
and Applications* (2008), §1.1, as an example for §3.3.6. -/
def symbolAvoidanceAutomaton {L : Language} [Finite (Symbol L)]
    (b : Symbol L) : BottomUpTreeAutomaton L Unit where
  final := Set.univ
  step := fun f _ _ => (⟨_, f⟩ : Symbol L) ≠ b

/-- On every ground term, the empty-track formula for `b` has exactly the language recognized
by the one-state automaton forbidding `b`. Both the root and all strict descendants are tested.

Sources: Derived here from Comon et al., *Tree Automata Techniques and Applications* (2008),
§§1.1 and 3.3.3; an instance of the correspondence in §3.3.6, Lemma 3.3.6. -/
theorem emptySet_rankedTreeLanguage {L : Language} {k m : ℕ} [Finite (Symbol L)]
    (bound : ∀ {r}, L.Functions r → r ≤ k)
    (symbols : Fin m ≃ Symbol L) (j : Fin m) :
    (Formula.emptySet j.succ).rankedTreeLanguage bound symbols =
      (symbolAvoidanceAutomaton (symbols j)).language := by
  let B := symbolAvoidanceAutomaton (symbols j)
  have run (t : L.Term Empty) : positionsWhere bound (· = symbols j) t = ∅ ↔
      ∃ ρ, B.IsRun t ρ ∧ ρ .root = () := by
    induction t with
    | var e => exact e.elim
    | func f ts ih =>
      rw [positionsWhere_func_eq_empty, BottomUpTreeAutomaton.exists_run_func_iff]
      constructor
      · rintro ⟨hf, hc⟩
        exact ⟨fun _ => (), hf, fun i => (ih i).mp (hc i)⟩
      · rintro ⟨qs, hf, hc⟩
        exact ⟨hf, fun i => (ih i).mpr (hc i)⟩
  ext t
  change (Formula.emptySet j.succ).Realize Fin.elim0 (treeCode bound symbols t) ↔ t ∈ B.language
  rw [Formula.realize_emptySet, treeCode, Fin.cons_succ, run,
    BottomUpTreeAutomaton.mem_language_iff]
  exact ⟨fun h => ⟨(), Set.mem_univ _, h⟩, fun ⟨_, _, h⟩ => h⟩

end Cslib.Logic.WSkS
