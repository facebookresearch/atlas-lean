/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import MathlibExt.GroupTheory.FiniteStateTreeAutomorphism
import Mathlib.Data.Set.Finite.Range

/-!
# Automaton groups from invertible Mealy automata

A state rewrites the next letter by its output permutation and advances using the original
input letter. Reading a prefix determines the state acting on the suffix, so the sections of
each state permutation are among the original finite family of state actions.

## References

* P. Gillibert, *An automaton group with undecidable order and Engel problems*, Journal of
  Algebra 497 (2018), 363–392, [arXiv:1710.09733v2](https://arxiv.org/abs/1710.09733v2), §2.
  We use the recursive word action and the definition of its generated group. Permutations
  use Mathlib's composition convention.
-/

public section

namespace MathlibExt.GroupTheory

open FiniteStateTree

/-- A finite invertible Mealy automaton with states `Fin q` and alphabet `Fin d`. At each state
there is a transition for each input letter and a permutation of the alphabet for the output. -/
structure InvertibleMealy (q d : ℕ) where
  /-- The next state after reading an input letter. -/
  next : Fin q → Fin d → Fin q
  /-- The letter permutation at a state. -/
  output : Fin q → Equiv.Perm (Fin d)

namespace InvertibleMealy

variable {q d : ℕ}

/-- The state reached from `p` after reading the input word, from left to right. -/
@[expose] def reached (A : InvertibleMealy q d) (p : Fin q) : List (Fin d) → Fin q
  | [] => p
  | x :: w => reached A (A.next p x) w

variable (A : InvertibleMealy q d)

/-- The empty input leaves the state unchanged. -/
@[simp] theorem reached_nil (p : Fin q) : A.reached p [] = p := by
  rw [reached]

/-- Reading a nonempty word first follows the transition for its first letter. -/
@[simp] theorem reached_cons (p : Fin q) (x : Fin d) (w : List (Fin d)) :
    A.reached p (x :: w) = A.reached (A.next p x) w := by
  rw [reached]

/-- Apply the state action to a finite input word, rewriting each letter by the current
state's output permutation and following the transition for the original letter. -/
@[expose] def run (A : InvertibleMealy q d) (p : Fin q) : List (Fin d) → List (Fin d)
  | [] => []
  | x :: w => A.output p x :: run A (A.next p x) w

/-- Decode a finite output word, recovering the original letter by the inverse output
permutation before following its transition. -/
@[expose] def decode (A : InvertibleMealy q d) (p : Fin q) : List (Fin d) → List (Fin d)
  | [] => []
  | y :: w =>
    let x := (A.output p).symm y
    x :: decode A (A.next p x) w

/-- The permutation of finite words at state `p`. It fixes the empty word and sends `x :: w`
to `A.output p x :: A.statePerm (A.next p x) w`. Its inverse fixes the empty word; on `y :: w`
it recovers `x = (A.output p).symm y` and prepends `x` to the inverse action at `A.next p x`
on `w`. -/
@[expose] def statePerm (p : Fin q) : Equiv.Perm (List (Fin d)) where
  toFun := A.run p
  invFun := A.decode p
  left_inv := by
    intro w
    induction w generalizing p with
    | nil => rfl
    | cons x w ih => simp only [run, decode, Equiv.symm_apply_apply, ih]
  right_inv := by
    intro w
    induction w generalizing p with
    | nil => rfl
    | cons x w ih => simp only [run, decode, Equiv.apply_symm_apply, ih]

/-- The state permutation fixes the root (empty word). -/
@[simp] theorem statePerm_apply_nil (p : Fin q) : A.statePerm p [] = [] := by
  unfold statePerm
  rfl

/-- The output letter is followed by the state action at the next state. The transition takes
its letter from the input, not the output. -/
@[simp] theorem statePerm_apply_cons (p : Fin q) (x : Fin d) (w : List (Fin d)) :
    A.statePerm p (x :: w) = A.output p x :: A.statePerm (A.next p x) w := by
  unfold statePerm
  rfl

/-- The inverse action also fixes the empty word. -/
@[simp] theorem statePerm_symm_apply_nil (p : Fin q) : (A.statePerm p).symm [] = [] := by
  unfold statePerm
  rfl

/-- The inverse action recovers the first input letter before choosing the state that decodes
the rest of the word. -/
@[simp] theorem statePerm_symm_apply_cons (p : Fin q) (y : Fin d) (w : List (Fin d)) :
    (A.statePerm p).symm (y :: w) =
      (A.output p).symm y :: (A.statePerm (A.next p ((A.output p).symm y))).symm w := by
  unfold statePerm
  rfl

/-- The word action preserves length. -/
@[simp] theorem length_statePerm (p : Fin q) (w : List (Fin d)) :
    (A.statePerm p w).length = w.length := by
  induction w generalizing p with
  | nil => simp
  | cons x w ih => simp [ih]

/-- The image of a concatenation consists of the image of the prefix followed by the action on
the suffix of the state reached after reading the prefix. -/
theorem statePerm_apply_append (p : Fin q) (u v : List (Fin d)) :
    A.statePerm p (u ++ v) = A.statePerm p u ++ A.statePerm (A.reached p u) v := by
  induction u generalizing p with
  | nil => simp
  | cons x u ih => simp [ih]

/-- Each state acts by an automorphism of the regular rooted tree of finite words. -/
theorem isTreeAut_statePerm (p : Fin q) : IsTreeAut (A.statePerm p) := by
  intro u v
  refine ⟨A.length_statePerm p u, ?_⟩
  rw [A.statePerm_apply_append, ← A.length_statePerm p u, List.take_left]

/-- The section at a prefix is exactly the action of the state reached after reading that
prefix. -/
theorem treeSection_statePerm (p : Fin q) (u : List (Fin d)) :
    treeSection (A.statePerm p) u = A.statePerm (A.reached p u) := by
  funext v
  change (A.statePerm p (u ++ v)).drop u.length = A.statePerm (A.reached p u) v
  rw [A.statePerm_apply_append, ← A.length_statePerm p u, List.drop_left]

/-- Each state permutation is finite-state: the set of sections is contained in the finite
range of the map from states to word actions. -/
theorem isFiniteStateAut_statePerm (p : Fin q) : IsFiniteStateAut (A.statePerm p) := by
  refine ⟨A.isTreeAut_statePerm p,
    (Set.finite_range fun s : Fin q => (A.statePerm s : List (Fin d) → List (Fin d))).subset ?_⟩
  rintro _ ⟨u, rfl⟩
  exact ⟨A.reached p u, (A.treeSection_statePerm p u).symm⟩

/-- The automaton group of `A`, generated by the word permutations of its states. The ambient
permutation group is used for the closure; every element of the closure is a finite-state
rooted-tree automorphism. -/
@[expose] def group : Subgroup (Equiv.Perm (List (Fin d))) :=
  Subgroup.closure (Set.range A.statePerm)

/-- Each state permutation lies in the generated automaton group. -/
theorem statePerm_mem_group (p : Fin q) : A.statePerm p ∈ A.group := by
  rw [group]
  exact Subgroup.subset_closure (Set.mem_range_self p)

/-- The finite range of the state action generates the automaton group. -/
theorem group_fg : A.group.FG :=
  (Subgroup.fg_iff _).2 ⟨Set.range A.statePerm, rfl, Set.finite_range _⟩

instance : Group.FG A.group := (Group.fg_iff_subgroup_fg _).2 A.group_fg

/-- A subgroup contains the automaton group exactly when it contains every state action. -/
theorem group_le_iff {H : Subgroup (Equiv.Perm (List (Fin d)))} :
    A.group ≤ H ↔ ∀ p, A.statePerm p ∈ H := by
  simp only [group, Subgroup.closure_le, Set.range_subset_iff, SetLike.mem_coe]

/-- The generated group is contained in the finite-state automorphism group of the tree. -/
theorem group_le_finiteStateAutomorphisms : A.group ≤ finiteStateAutomorphisms d := by
  exact A.group_le_iff.mpr fun p =>
    (mem_finiteStateAutomorphisms_iff _).2 (A.isFiniteStateAut_statePerm p)

end InvertibleMealy

/-- An abstract group is an automaton group if it is isomorphic to the group generated by the
states of some finite invertible Mealy automaton. Finite alphabets and finite sets of states
may be indexed by `Fin d` and `Fin q`, respectively. -/
@[expose] def IsAutomatonGroup (G : Type*) [Group G] : Prop :=
  ∃ (q d : ℕ) (A : InvertibleMealy q d), Nonempty (G ≃* A.group)

end MathlibExt.GroupTheory
