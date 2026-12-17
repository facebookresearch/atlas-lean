/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Algebra.Ring.Opposite

/-!
# Evaluation of coefficient endomorphism rings

Let $F:\mathcal C\to\mathcal D$ be a functor to a preadditive category and $X\in\mathcal C$.
Evaluation is a ring homomorphism $\operatorname{End}(F)\to\operatorname{End}(F(X))$.
It retains identity, composition and addition through the existing component maps.
Opposite evaluation is the corresponding source-action coefficient map.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v u' v'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable (F : C ⥤ D) (X : C)

/-- For a functor $F$ into a preadditive category and an object $X$, evaluation
of natural endomorphisms defines the ring map $a\mapsto a_X$.

Source: derived here.
-/
def coefficientEndEvaluation : End F →+* End (F.obj X) where
  toFun a := End.of (a.asHom.app X)
  map_one' := by apply End.ext; rfl
  map_mul' _ _ := by apply End.ext; rfl
  map_zero' := by
    apply End.ext
    have hs : (0 : End F).asHom = 0 := (End.addEquiv (X := F)).map_zero
    have ht : (0 : End (F.obj X)).asHom = 0 := (End.addEquiv (X := F.obj X)).map_zero
    change (0 : End F).asHom.app X = (0 : End (F.obj X)).asHom
    simpa only [hs, ht] using (rfl : (0 : F ⟶ F).app X = (0 : F.obj X ⟶ F.obj X))
  map_add' a b := by
    apply End.ext
    have hs : (a + b).asHom = a.asHom + b.asHom := (End.addEquiv (X := F)).map_add a b
    have ht : (End.of (a.asHom.app X) + End.of (b.asHom.app X)).asHom =
        a.asHom.app X + b.asHom.app X := (End.addEquiv (X := F.obj X)).map_add _ _
    change (a + b).asHom.app X = (End.of (a.asHom.app X) + End.of (b.asHom.app X)).asHom
    simpa only [hs, ht] using
      (rfl : (a.asHom + b.asHom).app X = a.asHom.app X + b.asHom.app X)

/-- Evaluation of a natural coefficient endomorphism has the same original
component: $\operatorname{ev}_X(a)=a_X$.

Source: derived here.
-/
@[simp] theorem coefficientEndEvaluation_asHom (a : End F) :
    (coefficientEndEvaluation F X a).asHom = a.asHom.app X := rfl

/-- For a coefficient functor into a preadditive category, opposite evaluation
gives the source coefficient map $\operatorname{End}(F)^{\mathrm{op}}\to
\operatorname{End}(F(X))^{\mathrm{op}}$.

Source: derived here.
-/
def coefficientEndEvaluationOpp : (End F)ᵐᵒᵖ →+* (End (F.obj X))ᵐᵒᵖ :=
  (coefficientEndEvaluation F X).op

/-- Opposite evaluation retains the original source component of each natural
coefficient endomorphism after forgetting the opposite structure.

Source: derived here.
-/
@[simp] theorem coefficientEndEvaluationOpp_unop (a : (End F)ᵐᵒᵖ) :
    (coefficientEndEvaluationOpp F X a).unop = coefficientEndEvaluation F X a.unop := rfl

/-- **The kernel of opposite evaluation.** For a functor $F$ into a preadditive
category, an opposite natural endomorphism evaluates to zero at $X$ if and only if
its original component at $X$ is zero.

Source: derived here.
-/
theorem coefficientEndEvaluationOpp_eq_zero_iff (a : (End F)ᵐᵒᵖ) :
    coefficientEndEvaluationOpp F X a = 0 ↔ a.unop.asHom.app X = 0 := by
  have hz : (0 : End (F.obj X)).asHom = 0 := (End.addEquiv (X := F.obj X)).map_zero
  constructor
  · intro h
    have hh := congrArg (fun z : (End (F.obj X))ᵐᵒᵖ => z.unop.asHom) h
    change a.unop.asHom.app X = (0 : End (F.obj X)).asHom at hh
    exact hh.trans hz
  · intro h
    apply MulOpposite.unop_injective
    apply End.ext
    change a.unop.asHom.app X = (0 : End (F.obj X)).asHom
    exact h.trans hz.symm

/-- Evaluation of coefficient endomorphism rings preserves every natural power.

Source: derived here.
-/
theorem coefficientEndEvaluation_pow (a : End F) (n : ℕ) :
    coefficientEndEvaluation F X (a ^ n) = (coefficientEndEvaluation F X a) ^ n :=
  (coefficientEndEvaluation F X).map_pow a n

/-- A coefficient transformation $\tau:F\Rightarrow G$ intertwines evaluations
of a natural identity endomorphism $r:\mathrm{Id}_{\mathcal D}\Rightarrow\mathrm{Id}_{\mathcal D}$.
The two evaluated maps are the original components $r_{F(X)},r_{G(X)}$.

Source: derived here.
-/
theorem coefficientEndEvaluation_identity_naturality {G : C ⥤ D} (τ : F ⟶ G)
    (r : End (𝟭 D)) :
    (coefficientEndEvaluation F X (End.of (Functor.whiskerLeft F r.asHom))).asHom ≫ τ.app X =
      τ.app X ≫
        (coefficientEndEvaluation G X (End.of (Functor.whiskerLeft G r.asHom))).asHom := by
  change r.asHom.app (F.obj X) ≫ τ.app X = τ.app X ≫ r.asHom.app (G.obj X)
  exact (r.asHom.naturality (τ.app X)).symm

end CategoryTheory
