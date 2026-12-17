/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.CoefficientSourceExtActionFaithfulness
public import MathlibExt.CategoryTheory.Preadditive.CoefficientEndEvaluation

/-!
# The coefficient ring representation on Ext

Let $F:\mathcal C\to\mathcal D$ be additive and preserve homology and projective objects
between abelian categories. For a projective resolution $P\to X$ and an actual supplied
comparison model $Q\to F(X)$, source precomposition gives a ring representation
$\operatorname{End}(F)^{\mathrm{op}}\to\operatorname{End}_{\mathbb Z}
(\operatorname{Ext}^n(F(X),M))$.

Addition and subtraction retain the original augmented chain representatives. An element
acts by zero in every degree and target exactly when its component at $X$ is zero.
Thus the full family of Ext actions has precisely the kernel of coefficient evaluation.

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
variable (M : D) (n : ℕ)

/-- **Zero coefficient action.** For an additive homology- and projective-preserving
functor $F$ and an actual supplied comparison model $Q\to F(X)$, the zero element of
$\operatorname{End}(F)^{\mathrm{op}}$ induces zero on $\operatorname{Ext}^n(F(X),M)$.

Source: derived here.
-/
theorem coefficientSourceExtAction_zero : coefficientSourceExtAction P Q ψ φ M n 0 = 0 := by
  ext ξ
  change coefficientSourceExtAction P Q ψ φ M n 0 ξ = 0
  rw [coefficientSourceExtAction_apply]
  have hz : (0 : (End F)ᵐᵒᵖ).unop.asHom.app X = 0 := by
    have hs : (0 : End F).asHom = 0 := (End.addEquiv (X := F)).map_zero
    change (0 : End F).asHom.app X = 0
    simpa only [hs] using (rfl : (0 : F ⟶ F).app X = (0 : F.obj X ⟶ F.obj X))
  rw [hz, Ext.mk₀_zero, Ext.zero_comp]

/-- **Additivity of coefficient action.** For an actual supplied projective coefficient
model and $a,b\in\operatorname{End}(F)^{\mathrm{op}}$, the action of $a+b$ is the sum of
their actions on each $\operatorname{Ext}^n(F(X),M)$.

Source: derived here.
-/
theorem coefficientSourceExtAction_add (a b : (End F)ᵐᵒᵖ) :
    coefficientSourceExtAction P Q ψ φ M n (a + b) =
      coefficientSourceExtAction P Q ψ φ M n a + coefficientSourceExtAction P Q ψ φ M n b := by
  ext ξ
  change coefficientSourceExtAction P Q ψ φ M n (a + b) ξ =
    coefficientSourceExtAction P Q ψ φ M n a ξ + coefficientSourceExtAction P Q ψ φ M n b ξ
  rw [coefficientSourceExtAction_apply, coefficientSourceExtAction_apply,
    coefficientSourceExtAction_apply]
  have ha : (a + b).unop.asHom.app X = a.unop.asHom.app X + b.unop.asHom.app X := by
    have hs : (a.unop + b.unop).asHom = a.unop.asHom + b.unop.asHom :=
      (End.addEquiv (X := F)).map_add _ _
    change (a.unop + b.unop).asHom.app X = _
    simpa only [hs] using
      (rfl : (a.unop.asHom + b.unop.asHom).app X = a.unop.asHom.app X + b.unop.asHom.app X)
  rw [ha, Ext.mk₀_add, Ext.add_comp]

/-- **The coefficient ring representation.** For an additive homology- and
projective-preserving functor $F$ and actual augmented projective comparisons, the
original source action is a ring map from $\operatorname{End}(F)^{\mathrm{op}}$ to
additive endomorphisms of $\operatorname{Ext}^n(F(X),M)$.

Source: derived here.
-/
def coefficientSourceExtRingHom : (End F)ᵐᵒᵖ →+* AddMonoid.End (Ext.{w} (F.obj X) M n) where
  toFun := coefficientSourceExtAction P Q ψ φ M n
  map_one' := (coefficientSourceExtAction P Q ψ φ M n).map_one
  map_mul' := (coefficientSourceExtAction P Q ψ φ M n).map_mul
  map_zero' := coefficientSourceExtAction_zero P Q ψ φ M n
  map_add' := coefficientSourceExtAction_add P Q ψ φ M n

/-- **The original action is retained.** The coefficient ring representation on a
supplied projective model has exactly the earlier source-precomposition action.

Source: derived here.
-/
@[simp] theorem coefficientSourceExtRingHom_apply (a : (End F)ᵐᵒᵖ)
    (ξ : Ext.{w} (F.obj X) M n) :
    coefficientSourceExtRingHom P Q ψ φ M n a ξ =
      coefficientSourceExtAction P Q ψ φ M n a ξ := rfl

/-- **Negative coefficient action.** On an actual supplied projective coefficient
model, $\rho(-a)\xi=-\rho(a)\xi$ for $a\in\operatorname{End}(F)^{\mathrm{op}}$ and
$\xi\in\operatorname{Ext}^n(F(X),M)$.

Source: derived here.
-/
theorem coefficientSourceExtAction_neg (a : (End F)ᵐᵒᵖ) (ξ : Ext.{w} (F.obj X) M n) :
    coefficientSourceExtAction P Q ψ φ M n (-a) ξ =
      -coefficientSourceExtAction P Q ψ φ M n a ξ :=
  congrArg (fun f : AddMonoid.End (Ext.{w} (F.obj X) M n) => f ξ)
    ((coefficientSourceExtRingHom P Q ψ φ M n).map_neg a)

/-- **Subtraction of coefficient actions.** On an actual supplied projective model,
$\rho(a-b)\xi=\rho(a)\xi-\rho(b)\xi$ in each Ext degree and target.

Source: derived here.
-/
theorem coefficientSourceExtAction_sub (a b : (End F)ᵐᵒᵖ)
    (ξ : Ext.{w} (F.obj X) M n) :
    coefficientSourceExtAction P Q ψ φ M n (a - b) ξ =
      coefficientSourceExtAction P Q ψ φ M n a ξ -
        coefficientSourceExtAction P Q ψ φ M n b ξ :=
  congrArg (fun f : AddMonoid.End (Ext.{w} (F.obj X) M n) => f ξ)
    ((coefficientSourceExtRingHom P Q ψ φ M n).map_sub a b)

/-- **The family kernel is evaluation's kernel.** For an actual supplied projective
coefficient model, $a\in\operatorname{End}(F)^{\mathrm{op}}$ acts by zero in every
degree and target if and only if its original component at $X$ is zero.

Source: derived here.
-/
theorem coefficientSourceExtAction_all_zero_iff_component_zero (a : (End F)ᵐᵒᵖ) :
    (∀ (M : D) (n : ℕ), coefficientSourceExtAction P Q ψ φ M n a = 0) ↔
      a.unop.asHom.app X = 0 := by
  constructor
  · intro h
    have hi := congrArg (fun f : AddMonoid.End (Ext.{w} (F.obj X) (F.obj X) 0) =>
      f (Ext.mk₀ (𝟙 (F.obj X)))) (h (F.obj X) 0)
    rw [coefficientSourceExtAction_identity_class] at hi
    change Ext.mk₀ (a.unop.asHom.app X) = 0 at hi
    apply (Ext.mk₀_bijective (F.obj X) (F.obj X)).1
    rw [Ext.mk₀_zero]
    exact hi
  · intro h M n
    ext ξ
    change coefficientSourceExtAction P Q ψ φ M n a ξ = 0
    rw [coefficientSourceExtAction_apply, h, Ext.mk₀_zero, Ext.zero_comp]

/-- **The family kernel equals the evaluation kernel.** For an actual supplied
projective coefficient model, an element of $\operatorname{End}(F)^{\mathrm{op}}$
acts by zero on every Ext degree and target exactly when opposite evaluation at $X$
sends it to zero.

Source: derived here.
-/
theorem coefficientSourceExtAction_all_zero_iff_evaluation_zero (a : (End F)ᵐᵒᵖ) :
    (∀ (M : D) (n : ℕ), coefficientSourceExtAction P Q ψ φ M n a = 0) ↔
      coefficientEndEvaluationOpp F X a = 0 := by
  rw [coefficientSourceExtAction_all_zero_iff_component_zero,
    coefficientEndEvaluationOpp_eq_zero_iff]

end CategoryTheory.ProjectiveResolution
