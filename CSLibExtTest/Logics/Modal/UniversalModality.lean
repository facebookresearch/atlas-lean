/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.UniversalModality

@[expose] public section

/-!
# Tests for the universal modality

The empty accessibility relation distinguishes universal from ordinary necessity. A two-step
nontransitive frame separates the derivability sets for `Ku` and `K4u`.
-/

namespace Cslib.Modal.Universal.Tests

open _root_.Cslib.Modal.Universal.Formula

private def noEdges : KripkeModel Bool ℕ where
  nonempty_world := inferInstance
  rel := fun _ _ ↦ False
  valuation := fun w _ ↦ w = false

example : Satisfies noEdges false (.box (.atom 0)) := fun _ h ↦ h.elim

example : ¬ Satisfies noEdges false (all (.atom 0)) := by
  intro h
  have hf := (satisfies_all noEdges false (.atom 0)).mp h true
  change true = false at hf
  cases hf

example : Satisfies noEdges true (some (.atom 0)) :=
  (satisfies_some noEdges true (.atom 0)).mpr ⟨false, rfl⟩

example : ((all (.box (.atom 0)) : Formula ℕ).subst fun _ ↦ (.bot : Formula ℕ)) =
    all (.box .bot) := rfl

example (p : Formula ℕ) : allBox p ∈ Ku ℕ := Derivable.interaction p

example (p : Formula ℕ) : allB p ∈ Ku ℕ := Derivable.b p

example (p : Formula ℕ) : allB p = .imp p (all (some p)) := rfl

example (p : Formula ℕ) : all (.box (.imp p p)) ∈ Ku ℕ :=
  Derivable.necAll (Derivable.nec (Derivable.tautology fun _ h ↦ h))

example (p : Formula ℕ) (σ : ℕ → Formula ℕ) : (allBox p).subst σ ∈ Ku ℕ :=
  (Ku.isNormal ℕ).subst σ (Derivable.interaction p)

private def chain (x y : Fin 3) : Prop := x.val + 1 = y.val

private theorem chain_not_trans : ¬ IsTrans (Fin 3) chain := by
  intro h
  have h02 : chain 0 2 := h.trans 0 1 2 rfl rfl
  change (1 : ℕ) = 2 at h02
  exact (by decide : (1 : ℕ) ≠ 2) h02

example : boxFour (.atom 0 : Formula ℕ) ∈ K4u ℕ := K4u.boxFour_mem _

example : boxFour (.atom 0 : Formula ℕ) ∉ Ku ℕ := by
  intro h
  exact chain_not_trans ((frameValid_boxFour_atom_iff 0).mp (Ku.sound h chain))

-- In the Nat-variable language, atomic distribution suffices for mixed modal inputs.
example (p : Formula ℕ) : allK (some p) (.box p) ∈ Ku ℕ := by
  let h := Ku.isNormal ℕ
  have h' : IsNormal (Ku ℕ) := IsNormal.of_variable_axioms (a := 0) (b := 1)
    (by decide) h.tautology (h.k _ _) (h.ku _ _) (h.t _) (h.four _) (h.b _)
    (h.interaction _) h.mp h.nec h.necAll h.subst
  exact h'.ku (some p) (.box p)

-- A single variable axiom suffices to apply leastness, including to non-atomic instances.
example {L : Set (Formula ℕ)} (h : IsNormal L) (h₄ : boxFour (.atom 7) ∈ L) :
    boxFour (all (.atom 0)) ∈ L :=
  K4u.least_of_atom h 7 h₄ (K4u.boxFour_mem _)

-- The frame correspondence requires no inhabitance hypothesis.
example (r : Empty → Empty → Prop) :
    FrameValid r (boxFour (.atom (0 : ℕ))) ↔ IsTrans Empty r :=
  frameValid_boxFour_atom_iff 0

example : (Hybrid.Formula.bot : Formula Empty) ∉ Ku Empty := Ku.not_bot_mem Empty

example : (Hybrid.Formula.bot : Formula Empty) ∉ K4u Empty := K4u.not_bot_mem Empty

end Cslib.Modal.Universal.Tests
