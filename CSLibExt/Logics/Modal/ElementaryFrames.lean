/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.StandardTranslation

/-!
# Global modal satisfiability over elementary frames

The elementary class of a first-order frame sentence consists of the nonempty frames that
realize it. Global satisfiability requires one model in that class that satisfies the modal
formula at every world; finite global satisfiability additionally requires a finite carrier.
We reuse the standard translation and prove the corresponding first-order reductions.

See [Michaliszyn, Otop, and Witkowski, *Satisfiability vs. Finite Satisfiability in Elementary
Modal Logics*, §1](https://arxiv.org/abs/1210.2481v1).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Cslib.Modal.ElementaryFrames

universe u v

variable {Atom : Type u} {W : Type v}

/-- Include the binary frame relation in the first-order modal language. -/
def frameInclusion (Atom : Type u) : frameLanguage →ᴸ modalLanguage Atom where
  onFunction {_} f := f.elim
  onRelation := fun {_} R ↦ match R with
    | .relR => .relR

/-- The frame underlying `M` realizes the first-order sentence `Φ`. -/
def FrameModels (M : KripkeModel W Atom) (Φ : frameLanguage.Sentence) : Prop :=
  @Sentence.Realize frameLanguage W (frameStructure M.rel) Φ

/-- There is a Kripke model on a frame realizing `Φ` in which `φ` holds at every world.
The carrier is in the universe of the atom type, as in first-order satisfiability. -/
def GlobalSatisfiable (Φ : frameLanguage.Sentence) (φ : Cslib.Modal.Formula Atom) : Prop :=
  ∃ (V : Type u) (M : KripkeModel V Atom), FrameModels M Φ ∧ M.Valid φ

/-- There is a Kripke model with a finite carrier on a frame realizing `Φ` in which `φ`
holds at every world. The carrier is in the universe of the atom type. -/
def FiniteGlobalSatisfiable (Φ : frameLanguage.Sentence) (φ : Cslib.Modal.Formula Atom) : Prop :=
  ∃ (V : Type u) (M : KripkeModel V Atom), Finite V ∧ FrameModels M Φ ∧ M.Valid φ

/-- The first-order sentence obtained by universally quantifying the standard translation
at its current-world variable. -/
def globalTranslation (φ : Cslib.Modal.Formula Atom) : (modalLanguage Atom).Sentence :=
  (standardTranslation 1 (.var (.inr 0)) φ).all

/-- In the first-order expansion of a Kripke model, the universal translation means validity. -/
theorem realize_globalTranslation (M : KripkeModel W Atom) (φ : Cslib.Modal.Formula Atom) :
    @Sentence.Realize (modalLanguage Atom) W (kripkeStructure M) (globalTranslation φ) ↔
      M.Valid φ := by
  let _ := kripkeStructure M
  change BoundedFormula.Realize (globalTranslation φ) (default : Empty → W) default ↔ _
  rw [globalTranslation, BoundedFormula.realize_all]
  exact forall_congr' fun w ↦ realize_standardTranslation M 1 (.var (.inr 0)) φ
    default (Fin.snoc default w)

/-- The frame axiom and the universal standard translation, in the modal first-order language. -/
def globalSentence (Φ : frameLanguage.Sentence) (φ : Cslib.Modal.Formula Atom) :
    (modalLanguage Atom).Sentence :=
  (frameInclusion Atom).onSentence Φ ⊓ globalTranslation φ

/-- The translated sentence imposes both the frame axiom and global modal truth. -/
theorem realize_globalSentence (M : KripkeModel W Atom) (Φ : frameLanguage.Sentence)
    (φ : Cslib.Modal.Formula Atom) :
    @Sentence.Realize (modalLanguage Atom) W (kripkeStructure M) (globalSentence Φ φ) ↔
      FrameModels M Φ ∧ M.Valid φ := by
  let _ := frameStructure M.rel
  let _ := kripkeStructure M
  let _ : (frameInclusion Atom).IsExpansionOn W :=
    ⟨fun f _ ↦ f.elim, fun R _ ↦ by cases R; rfl⟩
  exact (Sentence.realize_inf W).trans
    ((LHom.realize_onSentence W (frameInclusion Atom) Φ).and (realize_globalTranslation M φ))

/-- Recover a Kripke model from a nonempty first-order structure in the modal language. -/
def ofStructure (S : (modalLanguage Atom).Structure W) (hW : Nonempty W) : KripkeModel W Atom :=
  ⟨hW, fun s t ↦ S.RelMap .relR ![s, t], fun s a ↦ S.RelMap (.pred a) ![s]⟩

/-- Recovering the Kripke model and then expanding it preserves the original structure. -/
theorem kripkeStructure_ofStructure (S : (modalLanguage Atom).Structure W)
    (hW : Nonempty W) : kripkeStructure (ofStructure S hW) = S := by
  apply Language.Structure.ext
  · funext n f
    exact f.elim
  · funext n R xs
    cases R with
    | relR =>
      change S.RelMap .relR ![xs 0, xs 1] = S.RelMap .relR xs
      congr 1
      funext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    | pred a =>
      change S.RelMap (.pred a) ![xs 0] = S.RelMap (.pred a) xs
      congr 1
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl

/-- Global modal satisfiability is ordinary first-order satisfiability of `globalSentence`. -/
theorem globalSatisfiable_iff (Φ : frameLanguage.Sentence) (φ : Cslib.Modal.Formula Atom) :
    GlobalSatisfiable Φ φ ↔ ∃ (V : Type u) (_ : Nonempty V)
      (S : (modalLanguage Atom).Structure V),
      @Sentence.Realize (modalLanguage Atom) V S (globalSentence Φ φ) := by
  constructor
  · rintro ⟨V, M, h⟩
    exact ⟨V, M.nonempty_world, kripkeStructure M, (realize_globalSentence M Φ φ).mpr h⟩
  · rintro ⟨V, hV, S, h⟩
    refine ⟨V, ofStructure S hV, (realize_globalSentence _ Φ φ).mp ?_⟩
    rwa [kripkeStructure_ofStructure]

/-- The translation also preserves and reflects satisfiability on finite carriers. -/
theorem finiteGlobalSatisfiable_iff (Φ : frameLanguage.Sentence)
    (φ : Cslib.Modal.Formula Atom) :
    FiniteGlobalSatisfiable Φ φ ↔ ∃ (V : Type u) (_ : Nonempty V)
      (S : (modalLanguage Atom).Structure V),
      Finite V ∧ @Sentence.Realize (modalLanguage Atom) V S (globalSentence Φ φ) := by
  constructor
  · rintro ⟨V, M, hf, h⟩
    exact ⟨V, M.nonempty_world, kripkeStructure M, hf, (realize_globalSentence M Φ φ).mpr h⟩
  · rintro ⟨V, hV, S, hf, h⟩
    refine ⟨V, ofStructure S hV, hf, (realize_globalSentence _ Φ φ).mp ?_⟩
    rwa [kripkeStructure_ofStructure]

end Cslib.Modal.ElementaryFrames
