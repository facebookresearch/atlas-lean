/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.MixedDistributiveLawBaseChange

/-!
# Horizontal composition of mixed Eilenberg–Moore transport

The compositor for transport of compatible pairs has the ordinary algebra transport
compositor as its underlying algebra isomorphism. Its components also intertwine the
transported coactions. The horizontal composite of two compatible transformations
transports along this compositor.
-/

@[expose] public section

namespace CategoryTheory.MixedDistributiveLaw.BaseChange

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]
variable {T : Monad C} {G : Comonad C} {S : Monad D} {H : Comonad D}
variable {U : Monad E} {K : Comonad E}
variable {Λ : MixedDistributiveLaw T G} {Λ' : MixedDistributiveLaw S H}
variable {Λ'' : MixedDistributiveLaw U K}
variable {F₁ F₂ : C ⥤ D} {Q₁ Q₂ : D ⥤ E}
variable {M₁ : BaseChange Λ Λ' F₁} {M₂ : BaseChange Λ Λ' F₂}
variable {N₁ : BaseChange Λ' Λ'' Q₁} {N₂ : BaseChange Λ' Λ'' Q₂}

/-- Horizontal composition takes the same carrier transformation for both comparison squares. -/
def TwoCell.hcomp (α : TwoCell M₁ M₂) (β : TwoCell N₁ N₂) :
    TwoCell (M₁.comp N₁) (M₂.comp N₂) where
  carrier := α.carrier ◫ β.carrier
  monad_app := (α.toEM.hcomp β.toEM).compatibility_app
  comonad_app := (α.toCoEM.hcomp β.toCoEM).compatibility_app

/-- Direct and successive transport of compatible pairs are naturally isomorphic through the
algebra transport compositor, which is the identity on the common ambient carrier. -/
def bialgebraLiftCompIso (M : BaseChange Λ Λ' F₁) (N : BaseChange Λ' Λ'' Q₁) :
    (M.comp N).bialgebraLift ≅ M.bialgebraLift ⋙ N.bialgebraLift :=
  NatIso.ofComponents (fun A ↦
    Comonad.Coalgebra.isoMk ((M.monadBaseChange.liftCompIso N.monadBaseChange).app A.A) (by
      apply Monad.Algebra.Hom.ext
      let c : A.A.A ⟶ G.obj A.A.A := A.a.f
      let l : F₁.obj (G.obj A.A.A) ⟶ H.obj (F₁.obj A.A.A) :=
        M.comonadBaseChange.comparison.app A.A.A
      let n : Q₁.obj (H.obj (F₁.obj A.A.A)) ⟶ K.obj (Q₁.obj (F₁.obj A.A.A)) :=
        N.comonadBaseChange.comparison.app (F₁.obj A.A.A)
      change (Q₁.map (F₁.map c) ≫ (Q₁.map l ≫ n)) ≫ K.map (𝟙 _) =
        𝟙 _ ≫ (Q₁.map (F₁.map c ≫ l) ≫ n)
      rw [K.map_id, Category.comp_id, Category.id_comp, Q₁.map_comp, Category.assoc])) (by
    intro A B f
    apply Comonad.Coalgebra.Hom.ext
    apply Monad.Algebra.Hom.ext
    change Q₁.map (F₁.map f.f.f) ≫ 𝟙 _ = 𝟙 _ ≫ Q₁.map (F₁.map f.f.f)
    simp only [Category.comp_id, Category.id_comp])

/-- The horizontal composite of mixed comparison cells transports to the horizontal composite
on compatible pairs, conjugated by the compositors for the two comparison paths. -/
theorem TwoCell.bialgebraLift_hcomp (α : TwoCell M₁ M₂) (β : TwoCell N₁ N₂) :
    (α.hcomp β).bialgebraLift =
      (M₁.bialgebraLiftCompIso N₁).hom ≫ (α.bialgebraLift ◫ β.bialgebraLift) ≫
        (M₂.bialgebraLiftCompIso N₂).inv := by
  apply NatTrans.ext
  funext A
  apply Comonad.Coalgebra.Hom.ext
  apply Monad.Algebra.Hom.ext
  simp only [NatTrans.comp_app, NatTrans.hcomp_app]
  change (α.carrier ◫ β.carrier).app A.A.A =
    𝟙 _ ≫ (β.carrier.app (F₁.obj A.A.A) ≫ Q₂.map (α.carrier.app A.A.A)) ≫ 𝟙 _
  rw [NatTrans.hcomp_app]
  simp only [Category.id_comp, Category.comp_id]

end CategoryTheory.MixedDistributiveLaw.BaseChange
