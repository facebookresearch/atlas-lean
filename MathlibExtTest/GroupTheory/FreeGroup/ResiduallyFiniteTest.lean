/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.ResiduallyFinite
import MathlibExt.GroupTheory.ResiduallyFinite.Hopfian

/-!
# Tests for residual finiteness and the Hopf property
-/

private def word : FreeGroup (Fin 2) := FreeGroup.of 0 * (FreeGroup.of 1)⁻¹

private def wordTestHom : FreeGroup (Fin 2) →* Equiv.Perm Bool :=
  FreeGroup.lift fun i ↦ if i = 0 then Equiv.swap false true else 1

theorem word_survives_in_finite_quotient :
    ∃ H : FiniteIndexNormalSubgroup (FreeGroup (Fin 2)),
      (word : FreeGroup (Fin 2) ⧸ H.toSubgroup) ≠ 1 := by
  have h : wordTestHom word ≠ 1 := by
    intro heq
    have hfalse := congrArg (fun σ : Equiv.Perm Bool ↦ σ false) heq
    simp [wordTestHom, word] at hfalse
  have hw : word ≠ 1 := fun hw ↦ h (hw ▸ map_one wordTestHom)
  obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem word hw
  exact ⟨H, fun heq ↦ hH ((QuotientGroup.eq_one_iff word).mp heq)⟩

theorem swap_generators_injective :
    Function.Injective (FreeGroup.map (Equiv.swap (0 : Fin 2) 1)) :=
  MonoidHom.injective_of_surjective_of_fg_of_residuallyFinite _
    (FreeGroup.map_surjective (Equiv.swap (0 : Fin 2) 1).surjective)

-- Residual finiteness places no restriction on the rank of a free group.
theorem infinite_rank_residuallyFinite : Group.ResiduallyFinite (FreeGroup ℕ) :=
  inferInstance

-- The residual-finiteness instance applies at finite rank too.
example : Group.ResiduallyFinite (FreeGroup (Fin 2)) := inferInstance

private def shift : (ℕ → Equiv.Perm Bool) →* (ℕ → Equiv.Perm Bool) :=
  MonoidHom.pi fun n ↦ Pi.evalMonoidHom (fun _ ↦ Equiv.Perm Bool) n.succ

theorem residuallyFinite_with_noninjective_surjection :
    Group.ResiduallyFinite (ℕ → Equiv.Perm Bool) ∧
      ∃ f : (ℕ → Equiv.Perm Bool) →* (ℕ → Equiv.Perm Bool),
        Function.Surjective f ∧ ¬ Function.Injective f := by
  constructor
  · apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
    intro x hx
    obtain ⟨n, hn⟩ : ∃ n, x n ≠ 1 := by
      by_contra! h
      exact hx (funext h)
    exact ⟨Equiv.Perm Bool, inferInstance, inferInstance, Pi.evalMonoidHom _ n, hn⟩
  · refine ⟨shift, ?_, ?_⟩
    · intro x
      exact ⟨fun n ↦ Nat.casesOn n 1 x, rfl⟩
    · intro hinj
      let x : ℕ → Equiv.Perm Bool := fun n ↦ Nat.casesOn n (Equiv.swap false true) fun _ ↦ 1
      have h : x = 1 := hinj (show shift x = shift 1 from rfl)
      have hfalse := congrArg (fun y : ℕ → Equiv.Perm Bool ↦ y 0 false) h
      change true = false at hfalse
      contradiction

-- Finitely many generators cannot distinguish all the coordinate projections.
theorem not_fg_perm_sequences : ¬ Group.FG (ℕ → Equiv.Perm Bool) := by
  classical
  intro hfg
  obtain ⟨S, hS⟩ := Group.isMulFG_iff.mp hfg
  let pattern : ℕ → (S → Equiv.Perm Bool) := fun n x ↦ x.1 n
  apply not_injective_infinite_finite pattern
  intro i j hij
  by_contra hne
  have heval :
      Pi.evalMonoidHom (fun _ : ℕ ↦ Equiv.Perm Bool) i =
        Pi.evalMonoidHom (fun _ : ℕ ↦ Equiv.Perm Bool) j := by
    apply MonoidHom.eq_of_eqOn_dense hS
    intro x hx
    exact congrFun hij ⟨x, hx⟩
  let x (n : ℕ) : Equiv.Perm Bool := if n = i then Equiv.swap false true else 1
  have hx := congrArg (fun p : Equiv.Perm Bool ↦ p false) (DFunLike.congr_fun heval x)
  change x i false = x j false at hx
  simp [x, Ne.symm hne] at hx
