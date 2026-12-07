/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarEMLiteralContractionLift

/-!
# Naturality of the lifted Eilenberg–Moore bar contraction

The chosen lifts commute with the evaluated augmented bar map of an algebra morphism
between algebras with invertible actions. On carriers the section is the monad unit,
and in each degree the extra degeneracy is the outer unit with the successor rebracketing.
-/

public noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented

namespace CategoryTheory.Monad

universe v u

variable {C : Type u} [Category.{v} C] {T : Monad C} {A B : T.Algebra}

local notation "d[" n "]" => op (SimplexCategory.mk n)
local notation "evalMap[" φ "]" => (Functor.map (whiskeringObj _ _ emEvalAlgebra) (emHom φ))

private theorem literal_inv_app (A : T.Algebra) (n : ℕ) :
    (emLiteralIso A).inv.left.app d[n] = 𝟙 _ := by
  have h := congrArg (fun k ↦ k.left.app d[n]) (emLiteralIso A).hom_inv_id
  change (emLiteralIso A).hom.left.app d[n] ≫ (emLiteralIso A).inv.left.app d[n] = 𝟙 _ at h
  exact (Category.id_comp _).symm.trans
    ((congrArg (fun k ↦ k ≫ (emLiteralIso A).inv.left.app d[n])
      (emLiteralIso_hom_left_app A d[n])).symm.trans h)

private theorem chosen_s (A : T.Algebra) (n : ℕ) : (emExtra A).s n = (resolutionExtra A).s n := by
  change (emLiteralIso A).hom.left.app d[n] ≫ (resolutionExtra A).s n ≫
      (emLiteralIso A).inv.left.app d[n + 1] = _
  exact (congrArg₂ (fun k l ↦ k ≫ (resolutionExtra A).s n ≫ l)
    (emLiteralIso_hom_left_app A d[n]) (literal_inv_app A (n + 1))).trans
      ((Category.id_comp _).trans (Category.comp_id _))

private theorem literal_degree (φ : A ⟶ B) (n : ℕ) :
    (emLiteralHom φ).left.app d[n] = T.map ((monadPow T n).map φ.f) := by
  have h := congrArg (fun k ↦ k.left.app d[n]) (emLiteralResolution_naturality φ)
  change (emLiteralHom φ).left.app d[n] ≫ (emLiteralIso B).hom.left.app d[n] =
    (emLiteralIso A).hom.left.app d[n] ≫ (resolutionHom φ).left.app d[n] at h
  have hl := congrArg (fun k ↦ (emLiteralHom φ).left.app d[n] ≫ k)
    (emLiteralIso_hom_left_app B d[n])
  have hr := congrArg (fun k ↦ k ≫ (resolutionHom φ).left.app d[n])
    (emLiteralIso_hom_left_app A d[n])
  refine (Category.comp_id _).symm.trans (hl.symm.trans (h.trans (hr.trans ?_)))
  refine (Category.id_comp ((resolutionHom φ).left.app d[n])).trans ?_
  rw [resolutionHom_left]
  change ((twoSidedBarHom (𝟙 (RightModule.regular T)) (algebraLeftModuleHom φ)).app
    d[n]).app ⟨PUnit.unit⟩ = _
  rw [twoSidedBarHom_app_app_op_mk, algebraLeftModuleHom_f_app]
  exact Category.comp_id _

private theorem carrier_s_naturality (φ : A ⟶ B) (n : ℕ) :
    (emExtra A).s n ≫ (emLiteralHom φ).left.app d[n + 1] =
      (emLiteralHom φ).left.app d[n] ≫ (emExtra B).s n := by
  let a := T.map (eqToHom (monadPow_succ_obj_eq T n A.A))
  let b := T.map (eqToHom (monadPow_succ_obj_eq T n B.A))
  let ai := eqToHom (BarRegularContraction.barObj_obj_succ_eq
    (algebraLeftModule A) n ⟨PUnit.unit⟩).symm
  let bi := eqToHom (BarRegularContraction.barObj_obj_succ_eq
    (algebraLeftModule B) n ⟨PUnit.unit⟩).symm
  have ha : ai ≫ a = 𝟙 _ :=
    (congrArg (ai ≫ ·) (eqToHom_map T.toFunctor (monadPow_succ_obj_eq T n A.A))).trans
      (BarRegularContraction.eqToHom_symm_comp_eq _)
  have hb : bi ≫ b = 𝟙 _ :=
    (congrArg (bi ≫ ·) (eqToHom_map T.toFunctor (monadPow_succ_obj_eq T n B.A))).trans
      (BarRegularContraction.eqToHom_symm_comp_eq _)
  let : IsIso b := (T.toFunctor.mapIso (eqToIso (monadPow_succ_obj_eq T n B.A))).isIso_hom
  let g := T.map ((monadPow T n).map φ.f)
  let h := T.map ((monadPow T (n + 1)).map φ.f)
  have hh : h ≫ b = a ≫ T.map g := by
    simpa only [Functor.map_comp, a, b, g, h] using
      congrArg T.toFunctor.map (monadPow_succ_obj_eq_naturality T n φ.f)
  have hinv : ai ≫ h = T.map g ≫ bi := by
    apply (cancel_mono b).mp
    have hleft : (ai ≫ h) ≫ b = T.map g :=
      (Category.assoc _ _ _).trans ((congrArg (ai ≫ ·) hh).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ T.map g) ha).trans (Category.id_comp _))))
    have hright : (T.map g ≫ bi) ≫ b = T.map g :=
      (Category.assoc _ _ _).trans ((congrArg (T.map g ≫ ·) hb).trans (Category.comp_id _))
    exact hleft.trans hright.symm
  have hsA : (emExtra A).s n = T.η.app _ ≫ ai :=
    (chosen_s A n).trans ((resolutionExtra_s A n).trans (BarRegularContraction.s_app _ _ _))
  have hsB : (emExtra B).s n = T.η.app _ ≫ bi :=
    (chosen_s B n).trans ((resolutionExtra_s B n).trans (BarRegularContraction.s_app _ _ _))
  exact (congrArg₂ (fun k l ↦ k ≫ l) hsA (literal_degree φ (n + 1))).trans
    ((Category.assoc _ _ _).trans ((congrArg (T.η.app _ ≫ ·) hinv).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ bi) (T.η.naturality g).symm).trans
        ((Category.assoc _ _ _).trans
          (congrArg₂ (fun k l ↦ k ≫ l) (literal_degree φ n) hsB).symm)))))

variable [IsIso A.a] [IsIso B.a]

/-- The chosen algebra-valued extra degeneracies commute with the actual evaluated bar map. -/
theorem emExtraAlgebra_naturality (φ : A ⟶ B) (n : ℕ) :
    (emExtraAlgebra A).s n ≫ evalMap[φ].left.app d[n + 1] =
      evalMap[φ].left.app d[n] ≫ (emExtraAlgebra B).s n := by
  apply T.forget.map_injective
  have hA := congrArg (fun x ↦ x.s n) (emExtraAlgebra_map A)
  have hB := congrArg (fun x ↦ x.s n) (emExtraAlgebra_map B)
  exact (congrArg (· ≫ (emLiteralHom φ).left.app d[n + 1]) hA).trans
    ((carrier_s_naturality φ n).trans (congrArg ((emLiteralHom φ).left.app d[n] ≫ ·) hB).symm)

/-- The lifted augmentation sections commute with the target component of the evaluated bar map. -/
theorem emExtraAlgebra_section_naturality (φ : A ⟶ B) :
    (emExtraAlgebra A).s' ≫ evalMap[φ].left.app d[0] =
      evalMap[φ].right ≫ (emExtraAlgebra B).s' := by
  apply T.forget.map_injective
  have hA := (congrArg ExtraDegeneracy.s' (emExtraAlgebra_map A)).trans (emExtra_s' A)
  have hB := (congrArg ExtraDegeneracy.s' (emExtraAlgebra_map B)).trans (emExtra_s' B)
  exact (congrArg₂ (fun k l ↦ k ≫ l) hA (literal_degree φ 0)).trans
    ((T.η.naturality φ.f).symm.trans
      (congrArg₂ (fun k l ↦ k ≫ l) (emLiteralHom_right φ) hB).symm)

end CategoryTheory.Monad
