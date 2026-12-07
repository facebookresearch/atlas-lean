/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.AugmentedBarBaseChangeCoherence
public import MathlibExt.CategoryTheory.Monad.BarEilenbergMoore

/-!
# Strong base change of the algebra-valued augmented bar

The degree comparison is the free-algebra comparison followed by the free map of the
comparison of powers. Its underlying morphism is the degree comparison of the regular bar.
Faithfulness of forgetting the algebra structure then gives the simplicial and augmentation
compatibilities in the algebra category.
-/

public noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Monad.StrongEMBaseChange

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {T : Monad C} {S : Monad D} {F : C ⥤ D} (M : StrongEMBaseChange T S F)

local notation "cross" => crossMonadPowerIso T S F M.comparisonIso.symm
local notation "rebracket" => monadPow_succ_obj_eq

private theorem cross_outer (n : ℕ) (X : C) :
    F.map (eqToHom (rebracket T n X).symm) ≫ (cross (n + 1) X).hom ≫
        eqToHom (rebracket S n (F.obj X)) =
      (M.comparisonIso.app ((monadPow T n).obj X)).inv ≫ S.map (cross n X).hom := by
  induction n generalizing X with
  | zero =>
    change F.map (𝟙 (T.obj X)) ≫
        (𝟙 (F.obj (T.obj X)) ≫ (M.comparisonIso.app X).inv) ≫ 𝟙 (S.obj (F.obj X)) =
      (M.comparisonIso.app X).inv ≫ S.map (𝟙 (F.obj X))
    simp only [Functor.map_id, Category.id_comp]
  | succ n ih =>
    let a := (M.comparisonIso.app X).inv
    change F.map (eqToHom (rebracket T n (T.obj X)).symm) ≫
        ((cross (n + 1) (T.obj X)).hom ≫ (monadPow S (n + 1)).map a) ≫
          eqToHom (rebracket S n (S.obj (F.obj X))) =
      (M.comparisonIso.app ((monadPow T n).obj (T.obj X))).inv ≫
        S.map ((cross n (T.obj X)).hom ≫ (monadPow S n).map a)
    simp only [Category.assoc]
    rw [monadPow_succ_obj_eq_naturality S n a,
      (reassoc_of% (ih (T.obj X))), ← S.map_comp]

/-- In each degree, base change first uses the inverse free-algebra comparison and
then the free-algebra map of the power comparison. -/
def emEvaluatedDegreeIso (A : T.Algebra) (n : ℕ) :
    M.lift.obj ((emEvaluatedAugmented A).left.obj (op (SimplexCategory.mk n))) ≅
      (emEvaluatedAugmented (M.lift.obj A)).left.obj (op (SimplexCategory.mk n)) :=
  ((M.freeIso.app ((monadPow T n).obj A.A)).symm ≪≫ S.free.mapIso (cross n A.A))

/-- The underlying arrow of the algebra comparison is the actual regular bar degree map. -/
theorem forget_emEvaluatedDegreeIso_hom (A : T.Algebra) (n : ℕ) :
    S.forget.map (M.emEvaluatedDegreeIso A n).hom = (M.resolutionDegreeIso A n).hom := by
  change (M.comparisonIso.app ((monadPow T n).obj A.A)).inv ≫ S.map (cross n A.A).hom =
    (F.map (eqToHom (rebracket T n A.A).symm) ≫ (cross (n + 1) A.A).hom) ≫
      eqToHom (rebracket S n (F.obj A.A))
  rw [Category.assoc, M.cross_outer]

private theorem forget_evaluated_map (A : T.Algebra) {Δ Θ : SimplexCategoryᵒᵖ} (g : Δ ⟶ Θ) :
    T.forget.map ((emEvaluatedAugmented A).left.map g) = (resolutionBar A).map g := by
  obtain ⟨⟨n⟩⟩ := Δ
  obtain ⟨⟨m⟩⟩ := Θ
  have he := (emLiteralBarIso A).hom.naturality g
  rw [emLiteralBarIso_hom_app, emLiteralBarIso_hom_app] at he
  exact (Category.comp_id _).symm.trans (he.trans (Category.id_comp _))

private def emDegreeIsoAt (A : T.Algebra) (Δ : SimplexCategoryᵒᵖ) :
    M.lift.obj ((emEvaluatedAugmented A).left.obj Δ) ≅
      (emEvaluatedAugmented (M.lift.obj A)).left.obj Δ := by
  obtain ⟨⟨n⟩⟩ := Δ
  exact M.emEvaluatedDegreeIso A n

private theorem forget_emDegreeIsoAt (A : T.Algebra) (Δ : SimplexCategoryᵒᵖ) :
    S.forget.map (M.emDegreeIsoAt A Δ).hom = (M.resolutionBarIso A).hom.app Δ := by
  obtain ⟨⟨n⟩⟩ := Δ
  exact M.forget_emEvaluatedDegreeIso_hom A n

private def emEvaluatedBarIso (A : T.Algebra) :
    (emEvaluatedAugmented A).left ⋙ M.lift ≅ (emEvaluatedAugmented (M.lift.obj A)).left :=
  NatIso.ofComponents (M.emDegreeIsoAt A) (by
    intro Δ Θ g
    apply S.forget.map_injective
    change F.map (T.forget.map ((emEvaluatedAugmented A).left.map g)) ≫
        S.forget.map (M.emDegreeIsoAt A Θ).hom =
      S.forget.map (M.emDegreeIsoAt A Δ).hom ≫
        S.forget.map ((emEvaluatedAugmented (M.lift.obj A)).left.map g)
    rw [forget_evaluated_map, M.forget_emDegreeIsoAt, M.forget_emDegreeIsoAt,
      forget_evaluated_map]
    exact (M.resolutionBarIso A).hom.naturality g)

private theorem forget_evaluated_aug_zero (A : T.Algebra) :
    T.forget.map ((emEvaluatedAugmented A).hom.app (op (SimplexCategory.mk 0))) = A.a := by
  have he := emLiteralAugmented_hom_zero A
  unfold emLiteralAugmented at he
  rw [SimplicialObject.Augmented.whiskeringObj_obj_hom_app_mk] at he
  exact he

/-- Strong base change compares the evaluated augmented bars in the target algebra category,
with identity on the transported algebra at the augmentation target. -/
def emEvaluatedAugmentedIso (A : T.Algebra) :
    (SimplicialObject.Augmented.whiskeringObj _ _ M.lift).obj (emEvaluatedAugmented A) ≅
      emEvaluatedAugmented (M.lift.obj A) := by
  refine Comma.isoMk (M.emEvaluatedBarIso A) (Iso.refl (M.lift.obj A)) ?_
  apply SimplicialObject.toConst_ext_zero
  apply S.forget.map_injective
  simp only [Functor.id_map, NatTrans.comp_app, Functor.map_comp, Iso.refl_hom,
    SimplicialObject.Augmented.whiskeringObj_obj_hom_app_mk]
  have hconst : ((SimplicialObject.const S.Algebra).map (𝟙 (M.lift.obj A))).app
      (op (SimplexCategory.mk 0)) = 𝟙 (M.lift.obj A) := rfl
  let a := M.lift.map ((emEvaluatedAugmented A).hom.app (op (SimplexCategory.mk 0)))
  have hr := (congrArg (fun k : M.lift.obj A ⟶ M.lift.obj A ↦ a ≫ k) hconst).trans
    (Category.comp_id a)
  refine Eq.trans ?_ (congrArg S.forget.map hr).symm
  have hd : (M.emEvaluatedBarIso A).hom.app (op (SimplexCategory.mk 0)) =
      (M.emEvaluatedDegreeIso A 0).hom := by
    unfold emEvaluatedBarIso emDegreeIsoAt
    rfl
  have hd' := (congrArg S.forget.map hd).trans
    ((M.forget_emEvaluatedDegreeIso_hom A 0).trans (M.resolutionDegreeIso_zero_hom A))
  have ha : S.forget.map a = F.map A.a := congrArg F.map (forget_evaluated_aug_zero A)
  have hleft := congrArg₂ (fun k l ↦ k ≫ l) hd' (forget_evaluated_aug_zero (M.lift.obj A))
  exact hleft.trans ((Iso.inv_hom_id_assoc (M.comparisonIso.app A.A) (F.map A.a)).trans ha.symm)

/-- The forward degree map of the augmented algebra comparison is the free-algebra composite. -/
theorem emEvaluatedAugmentedIso_hom_left_app (A : T.Algebra) (n : ℕ) :
    (M.emEvaluatedAugmentedIso A).hom.left.app (op (SimplexCategory.mk n)) =
      (M.emEvaluatedDegreeIso A n).hom := by
  unfold emEvaluatedAugmentedIso emEvaluatedBarIso emDegreeIsoAt
  rfl

/-- The backward degree map of the augmented algebra comparison is the inverse composite. -/
theorem emEvaluatedAugmentedIso_inv_left_app (A : T.Algebra) (n : ℕ) :
    (M.emEvaluatedAugmentedIso A).inv.left.app (op (SimplexCategory.mk n)) =
      (M.emEvaluatedDegreeIso A n).inv := by
  unfold emEvaluatedAugmentedIso emEvaluatedBarIso emDegreeIsoAt
  rfl

/-- The augmentation-target map is the identity of the transported algebra. -/
theorem emEvaluatedAugmentedIso_hom_right (A : T.Algebra) :
    (M.emEvaluatedAugmentedIso A).hom.right = 𝟙 (M.lift.obj A) := by
  unfold emEvaluatedAugmentedIso
  rfl

end CategoryTheory.Monad.StrongEMBaseChange
