/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.AbstractBindingTreeOperations

/-!
# Tests for abstract binding trees

The example signature has a binary operator whose first body binds two variables and whose
second body binds none, and a nullary operator. These tests use only the public operations
and computation lemmas on abstract binding trees.
-/

namespace Cslib.Languages.AbstractBindingTree.Tests

open NamedTree (resolve_var_bound resolve_var_free resolve_op alphaEquiv_iff_resolve_eq)

private inductive Op where
  | bind
  | atom

private abbrev arity : Op → ℕ
  | .bind => 2
  | .atom => 0

private abbrev binds : (o : Op) → Fin (arity o) → ℕ
  | .bind, i => if i.val = 0 then 2 else 0
  | .atom, i => Fin.elim0 i

private abbrev Named := NamedTree arity binds ℕ
private abbrev Tree := AbstractBindingTree arity binds ℕ

private def consecutive (start : ℕ) : Fin 2 ↪ ℕ :=
  ⟨fun j => start + j.val, fun _ _ h => Fin.ext (Nat.add_left_cancel h)⟩

private def namedBind (xs : Fin 2 ↪ ℕ) (left right : Named) : Named :=
  .op .bind (Fin.cases xs (fun _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩))
    (Fin.cases left (fun _ => right))

private def bind {n : ℕ} (left : Tree (2 + n)) (right : Tree (0 + n)) : Tree n :=
  .op .bind (Fin.cases left (fun _ => right))

-- Only the first argument sees the pair of binders, even when the second has the same name.
private theorem resolve_bind_vars (start x : ℕ) (j : Fin 2) :
    (namedBind (consecutive start) (.var (consecutive start j)) (.var x)).resolve Fin.elim0 =
      bind (.bvar j) (.fvar x) := by
  rw [namedBind, resolve_op, bind]
  apply congrArg (AbstractBindingTree.op Op.bind)
  funext i
  have h : ∀ j : Fin 2, j = 0 ∨ j = 1 := Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
  rcases h i with hi | hi <;> subst i
  · apply resolve_var_bound
    · exact Fin.append_left (consecutive start) Fin.elim0 j
    · intro k hk heq
      have e : consecutive start k = consecutive start j :=
        (Fin.append_left (consecutive start) Fin.elim0 k).symm.trans heq
      exact (ne_of_lt hk) ((consecutive start).injective e)
  · apply resolve_var_free
    intro k
    exact (Nat.not_lt_zero _ k.isLt).elim

example : (namedBind (consecutive 0) (.var 1) (.var 0)).resolve Fin.elim0 =
    bind (.bvar 1) (.fvar 0) := resolve_bind_vars 0 0 1

example : (namedBind (consecutive 10) (.var 11) (.var 0)).resolve Fin.elim0 =
    bind (.bvar 1) (.fvar 0) := resolve_bind_vars 10 0 1

-- The second of the two bound slots is preserved by consistent fresh renaming.
example : (namedBind (consecutive 0) (.var 1) (.var 0)) =α
    (namedBind (consecutive 10) (.var 11) (.var 0)) :=
  (alphaEquiv_iff_resolve_eq _ _).2 ((resolve_bind_vars 0 0 1).trans (resolve_bind_vars 10 0 1).symm)

-- Changing the reference from the second slot to the first is not α-renaming.
example : ¬ ((namedBind (consecutive 0) (.var 1) (.var 0)) =α
    (namedBind (consecutive 10) (.var 10) (.var 0))) := by
  intro h
  have he := (alphaEquiv_iff_resolve_eq _ _).1 h
  have he' := (resolve_bind_vars 0 0 1).symm.trans (he.trans (resolve_bind_vars 10 0 0))
  rw [bind, bind] at he'
  have ha : (bvar 1 : Tree 2) = bvar 0 :=
    congrFun (eq_of_heq (AbstractBindingTree.op.inj he').2) (0 : Fin 2)
  exact (by decide : (1 : Fin 2) ≠ 0) (AbstractBindingTree.bvar.inj ha)

-- A repeated name in the surrounding scope loses to the nearer slot.
example : (NamedTree.var 5 : Named).resolve (Fin.append (consecutive 5) (fun _ : Fin 1 => 5)) =
    bvar 0 := by
  apply resolve_var_bound
  · decide
  · intro j hj
    exact (not_lt_zero hj).elim

example : (bind (.bvar 1) (.fvar 0) : Tree 0).freeVars = {0} := by
  ext x
  rw [bind, mem_freeVars_op]
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.cases ?_ (fun _ => ?_) i
    · change x ∈ (bvar 1 : Tree 2).freeVars → x ∈ ({0} : Finset ℕ)
      simp
    · change x ∈ (fvar 0 : Tree 0).freeVars → x ∈ ({0} : Finset ℕ)
      simp
  · intro h
    refine ⟨1, ?_⟩
    change x ∈ (fvar 0 : Tree 0).freeVars
    simpa using h

example : (AbstractBindingTree.op Op.atom (fun i => i.elim0) : Tree 0).freeVars = ∅ := by
  ext x
  simp

-- Substituting a former binder name into its old scope must leave that name free.
example : ((namedBind (consecutive 0) (.var 3) (.var 0)).resolve Fin.elim0)[3 := (fvar 1 : Tree 0)] =
    bind (.fvar 1) (.fvar 0) := by
  have hresolve : (namedBind (consecutive 0) (.var 3) (.var 0)).resolve Fin.elim0 =
      bind (.fvar 3) (.fvar 0) := by
    rw [namedBind, resolve_op, bind]
    apply congrArg (AbstractBindingTree.op Op.bind)
    funext i
    have h : ∀ j : Fin 2, j = 0 ∨ j = 1 := Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
    rcases h i with hi | hi <;> subst i
    · apply resolve_var_free
      decide
    · apply resolve_var_free
      intro k
      exact (Nat.not_lt_zero _ k.isLt).elim
  rw [hresolve, bind, subst_op, bind]
  apply congrArg (AbstractBindingTree.op Op.bind)
  funext i
  have h : ∀ j : Fin 2, j = 0 ∨ j = 1 := Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
  rcases h i with hi | hi <;> subst i
  · change (fvar 3 : Tree 2)[3 := (fvar 1 : Tree 0).renameBound (Fin.natAdd 2)] = fvar 1
    rw [renameBound_fvar, subst_fvar, ite_eq_left rfl]
  · change (fvar 0 : Tree 0)[3 := (fvar 1 : Tree 0).renameBound (Fin.natAdd 0)] = fvar 0
    rw [renameBound_fvar, subst_fvar, ite_eq_right (by decide)]

-- An ambient slot used by the replacement shifts past both new local binders on the left.
example : (bind (.fvar 3) (.bvar 0) : Tree 1)[3 := (bvar 0 : Tree 1)] = bind (.bvar 2) (.bvar 0) := by
  rw [bind, subst_op, bind]
  apply congrArg (AbstractBindingTree.op Op.bind)
  funext i
  have h : ∀ j : Fin 2, j = 0 ∨ j = 1 := Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
  rcases h i with hi | hi <;> subst i
  · change (fvar 3 : Tree 3)[3 := (bvar 0 : Tree 1).renameBound (Fin.natAdd 2)] = bvar 2
    rw [renameBound_bvar, subst_fvar, ite_eq_left rfl]
    exact congrArg bvar (Fin.ext rfl)
  · change (bvar 0 : Tree 1)[3 := (bvar 0 : Tree 1).renameBound (Fin.natAdd 0)] = bvar 0
    exact subst_bvar _ _ _

end Cslib.Languages.AbstractBindingTree.Tests
