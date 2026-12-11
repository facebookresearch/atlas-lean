/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteEtaleCoproducts

/-! # Tests for disjoint unions of finite étale coverings -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
open FiniteEtaleOver (coproductCofan finiteCoproducts)

universe u v

variable {X : Scheme.{u}} {ι : Type v} [Finite ι]

-- The universal morphism in coverings is the actual scheme map induced by its components.
example (Y : ι → FiniteEtaleOver X) (Z : FiniteEtaleOver X) (g : ∀ i, Y i ⟶ Z) :
    ((finiteCoproducts Y).1.some.desc (Cofan.mk Z g)).left = Sigma.desc (fun i ↦ (g i).left) := by
  apply Sigma.hom_ext
  intro i
  exact (congrArg (fun k : Y i ⟶ Z ↦ k.left)
    ((finiteCoproducts Y).1.some.fac (Cofan.mk Z g) ⟨i⟩)).trans
    (Sigma.ι_comp_desc (fun j ↦ (g j).left) i).symm

-- Distinct summands in an actual two-cover family have empty intersection.
example (Y : Fin 2 → FiniteEtaleOver X) :
    IsEmpty ↥(pullback ((coproductCofan Y).inj 0).left ((coproductCofan Y).inj 1).left : Scheme) :=
  isEmpty_pullback_sigmaι_of_ne (fun i ↦ (Y i).left) (by decide : (0 : Fin 2) ≠ 1)

-- A family indexed by `Fin 0` contributes no points to the explicit coproduct.
example (Y : Fin 0 → FiniteEtaleOver X) : Nonempty (IsInitial (coproductCofan Y).pt) := by
  apply (FiniteEtaleOver.isInitial_iff_isEmpty _).mpr
  refine ⟨fun x ↦ ?_⟩
  exact Fin.elim0 ((sigmaOpenCover (fun j ↦ (Y j).left)).idx x)

-- The initial covering can be taken literally to have the empty scheme as its source.
example (X : Scheme.{u}) : IsInitial (MorphismProperty.Over.mk (P := finiteEtale) ⊤
    (Scheme.emptyTo X) ⟨inferInstanceAs (IsFinite _), inferInstanceAs (Etale _)⟩) :=
  IsInitial.isInitialOfObj (MorphismProperty.Over.forget finiteEtale ⊤ X ⋙ Over.forget X) _
    emptyIsInitial

-- Conversely, the chosen empty coproduct has empty source.
example (X : Scheme.{u}) : IsEmpty (⊥_ (FiniteEtaleOver X)).left :=
  (FiniteEtaleOver.isInitial_iff_isEmpty _).mp ⟨initialIsInitial⟩

-- Compare the categorical coproduct (not just the explicit cofan) in both target categories.
example (Y : ι → FiniteEtaleOver X) :
    IsIso (sigmaComparison (MorphismProperty.Over.forget finiteEtale ⊤ X) Y) := inferInstance

example (Y : ι → FiniteEtaleOver X) :
    (∐ Y).left ≅ ∐ fun i ↦ (Y i).left :=
  PreservesCoproduct.iso (MorphismProperty.Over.forget finiteEtale ⊤ X ⋙ Over.forget X) Y

-- The finite-morphism lemma needs no étaleness: a `Fin 3` family of finite maps.
example (Y : Fin 3 → Scheme.{u}) (f : ∀ i, Y i ⟶ X) (hf : ∀ i, IsFinite (f i)) :
    IsFinite (Sigma.desc f) :=
  IsFinite.sigmaDesc f hf
