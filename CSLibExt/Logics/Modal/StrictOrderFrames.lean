/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.ElementaryFrames
public import Mathlib.Data.Fintype.EquivFin

/-!
# A modal formula with only infinite strict-order models

On a transitive, irreflexive frame, a world satisfying both `◇p` and `□◇p`
starts a chain of distinct successors. The frame axioms themselves do not
impose seriality; the formula extends the chain by requiring successors.

See Michaliszyn, Otop and Witkowski, *Satisfiability vs. Finite Satisfiability in
Elementary Modal Logics*, [arXiv:1210.2481v1](https://arxiv.org/abs/1210.2481v1),
§1, p. 142, for the example.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Cslib.Modal.ElementaryFrames

universe u v

variable {Atom : Type u} {W : Type v}

/-- The frame sentence asserting irreflexivity and transitivity, without seriality. -/
def strictFrameSentence : frameLanguage.Sentence :=
  let relFormula {n : ℕ} (x y : Fin n) : frameLanguage.BoundedFormula Empty n :=
    .rel FrameRelations.relR ![.var (.inr x), .var (.inr y)]
  (relFormula (n := 1) 0 0).not.all ⊓
    (((relFormula (n := 3) 0 1 ⊓ relFormula 1 2).imp (relFormula 0 2)).all.all.all)

/-- A model's frame realizes the strict-order sentence exactly when its relation
is irreflexive and transitive. -/
theorem frameModels_strictFrameSentence_iff (M : KripkeModel W Atom) :
    FrameModels M strictFrameSentence ↔ Std.Irrefl M.rel ∧ IsTrans W M.rel := by
  let _ := frameStructure M.rel
  change BoundedFormula.Realize strictFrameSentence (default : Empty → W) default ↔ _
  simp only [strictFrameSentence, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_not, BoundedFormula.realize_imp]
  constructor
  · intro h
    exact ⟨⟨h.1⟩, ⟨fun a b c hab hbc => h.2 a b c ⟨hab, hbc⟩⟩⟩
  · intro h
    exact ⟨h.1.irrefl, fun a b c hstep => h.2.trans a b c hstep.1 hstep.2⟩

/-- The conjunction `◇φ ∧ □◇φ` fails even locally on every finite strict-order
frame. The box lets the successor chain continue, while transitivity keeps the
whole chain accessible from the original world. -/
theorem not_satisfies_dia_and_box_dia_of_finite [Finite W] (M : KripkeModel W Atom)
    (hirr : Std.Irrefl M.rel) (htrans : IsTrans W M.rel) (w : W) (φ : Formula Atom) :
    ¬ M.Satisfies w (φ.dia.and (.box φ.dia)) := by
  intro h
  obtain ⟨hfirst, hbox⟩ := (M.satisfies_and w _ _).mp h
  obtain ⟨first, hfirstRel, _⟩ := (M.satisfies_dia w φ).mp hfirst
  have next (x : {x : W // M.rel w x}) : ∃ y : {y : W // M.rel w y}, M.rel x.1 y.1 := by
    have hdia := (M.satisfies_box w _).mp hbox x.1 x.2
    obtain ⟨y, hxy, _⟩ := (M.satisfies_dia x.1 φ).mp hdia
    exact ⟨⟨y, htrans.trans _ _ _ x.2 hxy⟩, hxy⟩
  let chain : ℕ → {x : W // M.rel w x} :=
    Nat.rec ⟨first, hfirstRel⟩ (fun _ x => (next x).choose)
  let point : ℕ → W := fun n => (chain n).1
  have step (n : ℕ) : M.rel (point n) (point (n + 1)) := (next (chain n)).choose_spec
  have increasing (n : ℕ) : ∀ m < n, M.rel (point m) (point n) := by
    induction n with
    | zero =>
      intro m hmn
      exact (Nat.not_lt_zero m hmn).elim
    | succ n ih =>
      intro m hmn
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hmn) with hl | heq
      · exact htrans.trans _ _ _ (ih m hl) (step n)
      · subst m
        exact step n
  have injective : Function.Injective point := by
    intro m n heq
    rcases lt_trichotomy m n with hmn | hmn | hnm
    · have hrel := increasing n m hmn
      rw [heq] at hrel
      exact (hirr.irrefl (point n) hrel).elim
    · exact hmn
    · have hrel := increasing m n hnm
      rw [heq] at hrel
      exact (hirr.irrefl (point n) hrel).elim
  exact (Finite.of_injective point injective).false

/-- Over strict-order frames, `◇p ∧ □◇p` for one atom is globally satisfiable
on the natural numbers with their strict order and the atom true everywhere. -/
theorem globalSatisfiable_dia_and_box_dia :
    GlobalSatisfiable strictFrameSentence
      (((Formula.atom ()).dia).and (.box (Formula.atom ()).dia)) := by
  let M : KripkeModel ℕ Unit := ⟨⟨0⟩, (· < ·), fun _ _ => True⟩
  refine ⟨ℕ, M, (frameModels_strictFrameSentence_iff M).mpr ⟨⟨Nat.lt_irrefl⟩, ⟨fun _ _ _ => Nat.lt_trans⟩⟩, ?_⟩
  have hdia (n : ℕ) : M.Satisfies n (Formula.atom ()).dia :=
    (M.satisfies_dia n _).mpr ⟨n + 1, Nat.lt_succ_self n, trivial⟩
  intro n
  exact (M.satisfies_and n _ _).mpr ⟨hdia n, (M.satisfies_box n _).mpr fun m _ => hdia m⟩

/-- No formula of the shape `◇φ ∧ □◇φ` is finitely globally satisfiable over
strict-order frames, since a nonempty global model would give a local witness. -/
theorem not_finiteGlobalSatisfiable_dia_and_box_dia (φ : Formula Atom) :
    ¬ FiniteGlobalSatisfiable strictFrameSentence (φ.dia.and (.box φ.dia)) := by
  rintro ⟨V, M, hf, hframe, hvalid⟩
  let _ : Finite V := hf
  obtain ⟨hirr, htrans⟩ := (frameModels_strictFrameSentence_iff M).mp hframe
  obtain ⟨w⟩ := M.nonempty_world
  exact not_satisfies_dia_and_box_dia_of_finite M hirr htrans w φ (hvalid w)

end Cslib.Modal.ElementaryFrames
