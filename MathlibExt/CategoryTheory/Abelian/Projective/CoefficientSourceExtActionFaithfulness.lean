/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientSourceExtAction

/-!
# What the source coefficient-End action detects

For an additive homology- and projective-preserving functor $F$ and an object $X$,
the source action of $\operatorname{End}(F)^{\mathrm{op}}$ on all
$\operatorname{Ext}^n(F(X),M)$ depends exactly on evaluation at $X$.
Degree zero with target $F(X)$ reads the component $a_X$ by acting on the identity
class. Two coefficient elements induce equal actions in every degree and target
if and only if their components at $X$ are equal.

The same original component therefore gives the same action under any supplied
projective comparison model. This identifies the precise evaluation obstruction
responsible for the nonfaithful scalar example modulo four.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian

universe w u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
variable {F : C ⥤ D} [F.Additive] [F.PreservesHomology] [F.PreservesProjectiveObjects]
variable {X : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution (F.obj X))
variable (ψ : ProjectiveResolution.Hom Q (F.mapProjectiveResolution P) (𝟙 (F.obj X)))
variable (φ : ProjectiveResolution.Hom (F.mapProjectiveResolution P) Q (𝟙 (F.obj X)))

/-- For a supplied projective coefficient model and $a\in\operatorname{End}(F)^{\mathrm{op}}$,
the source action on the degree-zero identity class is exactly
$\operatorname{Ext}.\mathrm{mk}_0((a^{\mathrm{unop}})_X)$.

Source: derived here.
-/
theorem coefficientSourceExtAction_identity_class (a : (End F)ᵐᵒᵖ) :
    coefficientSourceExtAction P Q ψ φ (F.obj X) 0 a (Ext.mk₀ (𝟙 (F.obj X))) =
      Ext.mk₀ (a.unop.asHom.app X) := by
  change chainExtAction Q Q (coefficientConjugateHom P Q Q ψ φ a.unop.asHom).hom
      (F.obj X) 0 (Ext.mk₀ (𝟙 (F.obj X))) = _
  rw [chainExtAction_degreeZero_identity]
  congr 1
  exact chainBaseMap_of_hom Q Q (coefficientConjugateHom P Q Q ψ φ a.unop.asHom)

/-- For a supplied projective coefficient model, two coefficient endomorphisms
with the same component at $X$ act identically on every Ext target and degree.

Source: derived here.
-/
theorem coefficientSourceExtAction_eq_of_component_eq (a b : (End F)ᵐᵒᵖ)
    (h : a.unop.asHom.app X = b.unop.asHom.app X) (M : D) (n : ℕ) :
    coefficientSourceExtAction P Q ψ φ M n a = coefficientSourceExtAction P Q ψ φ M n b := by
  ext ξ
  rw [coefficientSourceExtAction_apply, coefficientSourceExtAction_apply, h]

/-- For a supplied projective coefficient model, equality of source actions in
all degrees and targets is equivalent to equality of the original coefficient
components at $X$. The degree-zero identity class proves the reverse implication.

Source: derived here.
-/
theorem coefficientSourceExtAction_all_eq_iff_component_eq (a b : (End F)ᵐᵒᵖ) :
    (∀ (M : D) (n : ℕ), coefficientSourceExtAction P Q ψ φ M n a =
      coefficientSourceExtAction P Q ψ φ M n b) ↔
      a.unop.asHom.app X = b.unop.asHom.app X := by
  constructor
  · intro h
    have hi := congrArg (fun f : AddMonoid.End (Ext.{w} (F.obj X) (F.obj X) 0) =>
      f (Ext.mk₀ (𝟙 (F.obj X)))) (h (F.obj X) 0)
    rw [coefficientSourceExtAction_identity_class, coefficientSourceExtAction_identity_class] at hi
    exact (Ext.mk₀_bijective (F.obj X) (F.obj X)).1 hi
  · intro h M n
    exact coefficientSourceExtAction_eq_of_component_eq P Q ψ φ a b h M n

/-- For two supplied projective resolutions of $X$ and two supplied coefficient
models of $F(X)$, the source action of a coefficient endomorphism is independent
of the actual augmented comparison representatives and models.

Source: derived here.
-/
theorem coefficientSourceExtAction_model_independent
    (P' : ProjectiveResolution X) (Q' : ProjectiveResolution (F.obj X))
    (ψ' : ProjectiveResolution.Hom Q' (F.mapProjectiveResolution P') (𝟙 (F.obj X)))
    (φ' : ProjectiveResolution.Hom (F.mapProjectiveResolution P') Q' (𝟙 (F.obj X)))
    (a : (End F)ᵐᵒᵖ) (M : D) (n : ℕ) :
    coefficientSourceExtAction P Q ψ φ M n a =
      coefficientSourceExtAction P' Q' ψ' φ' M n a := by
  ext ξ
  rw [coefficientSourceExtAction_apply, coefficientSourceExtAction_apply]

end CategoryTheory.ProjectiveResolution
