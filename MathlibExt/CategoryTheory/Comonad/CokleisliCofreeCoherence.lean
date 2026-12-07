/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Comonad.CokleisliEilenbergMoore

/-!
# Coherence of the cofree comparison under strong base change

Co-Kleisli transport uses the inverse of the strong coalgebra comparison. The cofree
comparison intertwines these two transports, including their identity and composition
constraints. Its inverse also respects compatible transformations of the carrier functors.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Comonad.StrongCoEMBaseChange

open Category

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]
variable {G : Comonad C} {H : Comonad D} {K : Comonad E}
variable {F : C ⥤ D} {Q : D ⥤ E}

private theorem inverseComparison_id_app (G : Comonad C) (X : C) :
    (id G).comparisonIso.inv.app X = 𝟙 (G.obj X) := by
  have h := (id G).comparisonIso.hom_inv_id_app X
  change 𝟙 (G.obj X) ≫ (id G).comparisonIso.inv.app X = 𝟙 (G.obj X) at h
  exact (Category.id_comp _).symm.trans h

private theorem inverseComparison_comp_app (M : StrongCoEMBaseChange G H F)
    (N : StrongCoEMBaseChange H K Q) (X : C) :
    (M.comp N).comparisonIso.inv.app X =
      N.comparisonIso.inv.app (F.obj X) ≫ Q.map (M.comparisonIso.inv.app X) := by
  apply (cancel_epi ((M.comp N).comparisonIso.hom.app X)).mp
  rw [Iso.hom_inv_id_app]
  change 𝟙 (Q.obj (F.obj (G.obj X))) =
    (Q.map (M.comparisonIso.hom.app X) ≫ N.comparisonIso.hom.app (F.obj X)) ≫
      N.comparisonIso.inv.app (F.obj X) ≫ Q.map (M.comparisonIso.inv.app X)
  rw [Category.assoc, Iso.hom_inv_id_app_assoc, ← Q.map_comp, Iso.hom_inv_id_app, Q.map_id]
  rfl

/-- The identity strong comparison induces the identity constraint for the actual co-Kleisli
transport. Its components are the co-Kleisli identities, represented by counits. -/
def cokleisliFunctorIdIso (G : Comonad C) :
    (id G).toCokleisliBaseChange.functor ≅ 𝟭 (Cokleisli G) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    let f₁ := (id G).toCokleisliBaseChange.functor.map f
    let f₂ : (id G).toCokleisliBaseChange.functor.obj X ⟶ Y := f
    change f₁ ≫ 𝟙 _ = 𝟙 _ ≫ f₂
    have hf : f₁ = f₂ := by
      apply Cokleisli.hom_ext
      change (id G).comparisonIso.inv.app X.of ≫ f.of = f.of
      exact (congrArg (· ≫ f.of) (inverseComparison_id_app G X.of)).trans (Category.id_comp _)
    exact (Category.comp_id f₁).trans (hf.trans (Category.id_comp f₂).symm))

/-- The composite of strong comparisons induces the composite co-Kleisli transport.
The compositor has identity co-Kleisli components; its naturality uses the reverse order
of the inverse comparisons. -/
def cokleisliFunctorCompIso (M : StrongCoEMBaseChange G H F) (N : StrongCoEMBaseChange H K Q) :
    (M.comp N).toCokleisliBaseChange.functor ≅
      M.toCokleisliBaseChange.functor ⋙ N.toCokleisliBaseChange.functor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    let f₁ := (M.comp N).toCokleisliBaseChange.functor.map f
    let f₂ : (M.comp N).toCokleisliBaseChange.functor.obj X ⟶
        (M.comp N).toCokleisliBaseChange.functor.obj Y :=
      (M.toCokleisliBaseChange.functor ⋙ N.toCokleisliBaseChange.functor).map f
    change f₁ ≫ 𝟙 _ = 𝟙 _ ≫ f₂
    have hf : f₁ = f₂ := by
      apply Cokleisli.hom_ext
      change (M.comp N).comparisonIso.inv.app X.of ≫ Q.map (F.map f.of) =
        N.comparisonIso.inv.app (F.obj X.of) ≫
          Q.map (M.comparisonIso.inv.app X.of ≫ F.map f.of)
      rw [inverseComparison_comp_app, Q.map_comp, Category.assoc]
    exact (Category.comp_id f₁).trans (hf.trans (Category.id_comp f₂).symm))

/-- The inverse cofree comparison commutes with the actual transported 2-cell. On carriers
this is compatibility with the inverse of the strong comparison. -/
theorem cokleisliToCofreeCoalgebraIso_inv_naturality {F₁ F₂ : C ⥤ D}
    {M : StrongCoEMBaseChange G H F₁} {N : StrongCoEMBaseChange G H F₂}
    (α : CoEMBaseChange.TwoCell M.toCoEMBaseChange N.toCoEMBaseChange) :
    Functor.whiskerRight (toCokleisliTwoCell α).natTrans (cokleisliToCofreeCoalgebra H) ≫
        N.cokleisliToCofreeCoalgebraIso.inv =
      M.cokleisliToCofreeCoalgebraIso.inv ≫
        (cokleisliToCofreeCoalgebra G).whiskerLeft α.lift := by
  ext X
  change (H.δ.app (F₁.obj X.of) ≫ H.map (H.ε.app (F₁.obj X.of) ≫ α.carrier.app X.of)) ≫
      N.comparisonIso.inv.app X.of =
    M.comparisonIso.inv.app X.of ≫ α.carrier.app (G.obj X.of)
  let base := F₁.obj X.of
  let f := α.carrier.app X.of
  have h : H.δ.app base ≫ H.map (H.ε.app base ≫ f) = H.map f := by
    rw [H.map_comp, Comonad.right_counit_assoc]
  exact (congrArg (· ≫ N.comparisonIso.inv.app X.of) h).trans
    ((toCokleisliTwoCell α).compatibility_app X.of)

/-- The inverse cofree comparison for identity strong base change commutes with the actual
unit constraints on coalgebra lifts and on co-Kleisli transports. -/
theorem cokleisliToCofreeCoalgebraIso_inv_id (G : Comonad C) :
    (id G).cokleisliToCofreeCoalgebraIso.inv ≫
        Functor.whiskerLeft (cokleisliToCofreeCoalgebra G) (CoEMBaseChange.liftIdIso G).hom =
      Functor.whiskerRight (cokleisliFunctorIdIso G).hom (cokleisliToCofreeCoalgebra G) := by
  ext X
  change (id G).comparisonIso.inv.app X.of ≫ 𝟙 (G.obj X.of) =
    G.δ.app X.of ≫ G.map (G.ε.app X.of)
  exact (Category.comp_id ((id G).comparisonIso.inv.app X.of)).trans
    ((inverseComparison_id_app G X.of).trans (G.right_counit X.of).symm)

/-- The inverse cofree comparison for composite strong base change equals the pasted inverse
comparisons after the actual co-Kleisli and coalgebra compositors. -/
theorem cokleisliToCofreeCoalgebraIso_inv_comp (M : StrongCoEMBaseChange G H F)
    (N : StrongCoEMBaseChange H K Q) :
    (M.comp N).cokleisliToCofreeCoalgebraIso.inv ≫
        Functor.whiskerLeft (cokleisliToCofreeCoalgebra G)
          (M.toCoEMBaseChange.liftCompIso N.toCoEMBaseChange).hom =
      Functor.whiskerRight (M.cokleisliFunctorCompIso N).hom (cokleisliToCofreeCoalgebra K) ≫
        Functor.whiskerLeft M.toCokleisliBaseChange.functor N.cokleisliToCofreeCoalgebraIso.inv ≫
        Functor.whiskerRight M.cokleisliToCofreeCoalgebraIso.inv N.lift := by
  ext X
  change (M.comp N).comparisonIso.inv.app X.of ≫ 𝟙 (Q.obj (F.obj (G.obj X.of))) =
    (K.δ.app (Q.obj (F.obj X.of)) ≫ K.map (K.ε.app (Q.obj (F.obj X.of)))) ≫
      (N.comparisonIso.inv.app (F.obj X.of) ≫ Q.map (M.comparisonIso.inv.app X.of))
  let invComp := (M.comp N).comparisonIso.inv.app X.of
  let paste := N.comparisonIso.inv.app (F.obj X.of) ≫ Q.map (M.comparisonIso.inv.app X.of)
  exact (Category.comp_id invComp).trans ((inverseComparison_comp_app M N X.of).trans
    ((Category.id_comp paste).symm.trans
      (congrArg (· ≫ paste) (K.right_counit (Q.obj (F.obj X.of))).symm)))

end CategoryTheory.Comonad.StrongCoEMBaseChange
