/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.Certificate

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

variable {E : Type*}

/-- **Decision-tree leaf count.** The size of a binary decision tree is the number of leaves,
including leaves that are unreachable if a coordinate is queried repeatedly.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §3.2, Definition 3.14, p. 74, for trees without repeated path queries. -/
def leafCount : DecisionTree E → ℕ
  | .leaf _ => 1
  | .node _ t f => t.leafCount + f.leafCount

private def paths (b : Bool) : DecisionTree E → List (List (E × Bool))
  | .leaf c => if c = b then [[]] else []
  | .node e t f => (paths b t).map ((e, true) :: ·) ++ (paths b f).map ((e, false) :: ·)

private theorem sizes (b : Bool) (T : DecisionTree E) :
    (paths b T).length ≤ T.leafCount ∧ ∀ l ∈ paths b T, l.length ≤ T.depth := by
  induction T with
  | leaf c => by_cases h : c = b <;> simp [h, paths, leafCount, depth]
  | node e t f ht hf =>
    refine ⟨by simpa [paths, leafCount] using Nat.add_le_add ht.1 hf.1, ?_⟩
    intro l hl
    simp only [paths, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · simp only [depth, List.length_cons]; have := ht.2 _ hp; omega
    · simp only [depth, List.length_cons]; have := hf.2 _ hp; omega

private theorem accepts (b : Bool) (T : DecisionTree E) (x : E → Bool) :
    T.eval x = b ↔ ∃ l ∈ paths b T, ∀ z ∈ l, x z.1 = z.2 := by
  induction T with
  | leaf c => by_cases h : c = b <;> simp [paths, eval, h]
  | node e t f ht hf =>
    have branch (v : Bool) (D : List (List (E × Bool))) :
        (∃ l ∈ D.map ((e,v) :: ·), ∀ z ∈ l, x z.1 = z.2) ↔
          x e = v ∧ ∃ l ∈ D, ∀ z ∈ l, x z.1 = z.2 := by
      constructor
      · rintro ⟨l, hl, sat⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
        exact ⟨sat _ List.mem_cons_self, p, hp, fun z hz => sat z (List.mem_cons_of_mem _ hz)⟩
      · rintro ⟨h, p, hp, sat⟩
        refine ⟨_, List.mem_map_of_mem hp, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h
        · exact sat z hz
    simp only [paths, List.mem_append, or_and_right, exists_or, branch, ← ht, ← hf, eval]
    cases x e <;> simp

/-- **Decision trees have small normal forms.** A Boolean decision tree with $s$ leaves and
depth $k$ has equivalent disjunctive and conjunctive normal forms, each of size at most $s$
and width at most $k$. In the conjunctive form a pair $(i,b)$ denotes the literal $x_i\ne b$;
in the disjunctive form it denotes $x_i=b$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §3.2, Definitions 3.13–3.14, pp. 73–74; §4.1, Proposition 4.5, p. 94.
The proof also permits repeated path queries. -/
theorem exists_bounded_normal_forms (T : DecisionTree E) :
    ∃ D C : List (List (E × Bool)),
      D.length ≤ T.leafCount ∧ C.length ≤ T.leafCount ∧
      (∀ l ∈ D, l.length ≤ T.depth) ∧ (∀ l ∈ C, l.length ≤ T.depth) ∧
      ∀ x, (T.eval x = true ↔ ∃ l ∈ D, ∀ z ∈ l, x z.1 = z.2) ∧
        (T.eval x = true ↔ ∀ l ∈ C, ∃ z ∈ l, x z.1 ≠ z.2) := by
  refine ⟨paths true T, paths false T, (sizes ..).1, (sizes ..).1, (sizes ..).2,
    (sizes ..).2, fun x => ⟨accepts true T x, ?_⟩⟩
  classical
  simpa only [Bool.not_eq_false, not_exists, not_and, Classical.not_forall, not_imp,
    exists_prop] using not_congr (accepts false T x)

end StatMech.OSSS.DecisionTree
