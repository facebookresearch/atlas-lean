/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedHomComparisonZero
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyonedaZero
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ZeroComposition

/-!
# Canonical degree-zero coherence of the derived Hom comparison

The lifted Ext-size, derived Coyoneda, derived natural-isomorphism and exact-postcomposition
steps all preserve the actual zero units. Their composite therefore sends `Ext.mk₀ f` to
the native zeroth derived unit applied to the ordinary Hom representation of `f`.

This identifies the raw adjunction comparison with its normalized zero component. It adds
no positive-packet agreement or boundedness assumption.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
universe w₁ w₂ w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{w₁} C] [HasExt.{w₂} C]

/-- The actual lifted size comparison preserves the native zero morphism class. -/
theorem uliftSizeIso_hom_mk₀ (Z Q : C) (f : Z ⟶ Q) :
    (uliftSizeIso.{w₁, w₂, v, u} Z 0).hom.app Q (ULift.up (mk₀.{w₁, v, u} f)) =
      ULift.up (mk₀.{w₂, v, u} f) := by
  letI : HasDerivedCategory.{max u v} C := HasDerivedCategory.standard C
  change ULift.up (sizeEquiv.{max u v, w₁, w₂, v, u} Z Q 0 (mk₀.{w₁, v, u} f)) = _
  rw [sizeEquiv_mk₀]

end CategoryTheory.Abelian.Ext

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  [EnoughInjectives C] [HasExt.{w} C]

/-- The raw constructed comparison carries every Ext-zero morphism to the actual derived unit. -/
theorem derivedHomIsoOfHomEquiv_zero_mk₀ (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    (a : ∀ Q : C, (Z ⟶ Q) ≃+ G.obj Q)
    (ha : ∀ {Q Q' : C} (f : Q ⟶ Q') (g : Z ⟶ Q),
      a Q' (g ≫ f) = G.map f (a Q g)) (Q : C) (f : Z ⟶ Q) :
    (derivedHomIsoOfHomEquiv Z G a ha 0).hom.app Q (Ext.mk₀.{w, v, u} f) =
      G.toRightDerivedZero.app Q (a Q f) := by
  letI : HasExt.{v} C := hasExt_of_enoughInjectives C
  let P : C ⥤ AddCommGrpCat.{v} := preadditiveCoyoneda.obj (op Z)
  let U : AddCommGrpCat.{v} ⥤ AddCommGrpCat.{max v w} := AddCommGrpCat.uliftFunctor.{w, v}
  let V : AddCommGrpCat.{w} ⥤ AddCommGrpCat.{max v w} := AddCommGrpCat.uliftFunctor.{v, w}
  let α := homRepresentationUliftIso Z G a ha
  let i := derivedHomIso Z G α 0
  let l := derivedHomUliftIso Z G α 0
  let d := rightDerivedCoyonedaIsoExtFunctorObj Z 0
  let p := P.rightDerivedCompIso U 0
  let b := Functor.rightDerivedIsoOfNatIso α 0
  let g := G.rightDerivedCompIso V 0
  have hs : (Ext.uliftSizeIso.{w, v, v, u} Z 0).hom.app Q
      (ULift.up (Ext.mk₀.{w, v, u} f)) = ULift.up (Ext.mk₀.{v, v, u} f) :=
    Ext.uliftSizeIso_hom_mk₀ Z Q f
  have hd : U.map (d.inv.app Q) (ULift.up (Ext.mk₀.{v, v, u} f)) =
      U.map (P.toRightDerivedZero.app Q) (ULift.up f) := by
    change ULift.up (((rightDerivedCoyonedaIsoExtFunctorObj Z 0).app Q).inv
      (Ext.mk₀.{v, v, u} f)) = ULift.up (P.toRightDerivedZero.app Q f)
    exact congrArg ULift.up (rightDerivedCoyonedaIsoExtFunctorObj_inv_mk₀ Z Q f)
  have hp : p.inv.app Q (U.map (P.toRightDerivedZero.app Q) (ULift.up f)) =
      (P ⋙ U).toRightDerivedZero.app Q (ULift.up f) :=
    ConcreteCategory.congr_hom (Functor.rightDerivedCompIso_zero_unit_inv P U Q) (ULift.up f)
  have hb : b.hom.app Q ((P ⋙ U).toRightDerivedZero.app Q (ULift.up f)) =
      (G ⋙ V).toRightDerivedZero.app Q (α.hom.app Q (ULift.up f)) :=
    ConcreteCategory.congr_hom (Functor.toRightDerivedZero_rightDerivedIsoOfNatIso α Q)
      (ULift.up f)
  have hg : g.hom.app Q ((G ⋙ V).toRightDerivedZero.app Q (ULift.up (a Q f))) =
      V.map (G.toRightDerivedZero.app Q) (ULift.up (a Q f)) :=
    ConcreteCategory.congr_hom (Functor.rightDerivedCompIso_zero_unit G V Q) (ULift.up (a Q f))
  have hr := ConcreteCategory.congr_hom (derivedHomIso_hom_app_map Z G α 0 Q)
    (ULift.up (Ext.mk₀.{w, v, u} f))
  have h : ULift.up (i.hom.app Q (Ext.mk₀.{w, v, u} f)) =
      ULift.up (G.toRightDerivedZero.app Q (a Q f)) := by
    change V.map (i.hom.app Q) (ULift.up (Ext.mk₀.{w, v, u} f)) =
      V.map (G.toRightDerivedZero.app Q) (ULift.up (a Q f))
    calc
      _ = l.hom.app Q (ULift.up (Ext.mk₀.{w, v, u} f)) := hr
      _ = g.hom.app Q (b.hom.app Q (p.inv.app Q (U.map (d.inv.app Q)
          ((Ext.uliftSizeIso.{w, v, v, u} Z 0).hom.app Q
            (ULift.up (Ext.mk₀.{w, v, u} f)))))) := rfl
      _ = g.hom.app Q (b.hom.app Q (p.inv.app Q
          (U.map (P.toRightDerivedZero.app Q) (ULift.up f)))) := by rw [hs, hd]
      _ = g.hom.app Q (b.hom.app Q ((P ⋙ U).toRightDerivedZero.app Q (ULift.up f))) := by
        rw [hp]
      _ = g.hom.app Q ((G ⋙ V).toRightDerivedZero.app Q (α.hom.app Q (ULift.up f))) := by
        rw [hb]
      _ = g.hom.app Q ((G ⋙ V).toRightDerivedZero.app Q (ULift.up (a Q f))) := rfl
      _ = _ := hg
  exact congrArg ULift.down h

/-- The raw comparison is normalized by the ordinary Hom representation in degree zero. -/
theorem derivedHomIsoOfHomEquiv_zero_apply (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    [PreservesFiniteLimits G]
    (a : ∀ Q : C, (Z ⟶ Q) ≃+ G.obj Q)
    (ha : ∀ {Q Q' : C} (f : Q ⟶ Q') (g : Z ⟶ Q),
      a Q' (g ≫ f) = G.map f (a Q g)) (Q : C) (x : Ext.{w} Z Q 0) :
    G.rightDerivedZeroIsoSelf.hom.app Q
        ((derivedHomIsoOfHomEquiv Z G a ha 0).hom.app Q x) =
      a Q (Ext.addEquiv₀ x) := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective Z Q).surjective x
  have hf : Ext.addEquiv₀ (Ext.mk₀.{w, v, u} f) = f := Ext.addEquiv₀.apply_symm_apply f
  rw [hf, derivedHomIsoOfHomEquiv_zero_mk₀]
  exact ConcreteCategory.congr_hom (G.rightDerivedZeroIsoSelf_inv_hom_id_app Q) (a Q f)

end CategoryTheory.Abelian

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C]
  [EnoughInjectives C] [HasExt.{w} C]
  {F : AddCommGrpCat.{w} ⥤ C} {G : C ⥤ AddCommGrpCat.{w}} [F.Additive]

/-- The original raw adjunction comparison has the actual native zero normalization. -/
theorem extRightDerivedIso_zero_apply (adj : F ⊣ G) (Q : C)
    (x : Abelian.Ext.{w} (F.obj (AddCommGrpCat.of (ULift.{w} ℤ))) Q 0) :
    letI : G.Additive := adj.right_adjoint_additive
    letI : G.IsRightAdjoint := adj.isRightAdjoint
    G.rightDerivedZeroIsoSelf.hom.app Q ((adj.extRightDerivedIso 0).hom.app Q x) =
      adj.integerHomAddEquiv Q (Abelian.Ext.addEquiv₀ x) := by
  letI : G.Additive := adj.right_adjoint_additive
  letI : G.IsRightAdjoint := adj.isRightAdjoint
  exact Abelian.derivedHomIsoOfHomEquiv_zero_apply _ G (adj.integerHomAddEquiv)
    (fun f g => adj.integerHomAddEquiv_naturality f g) Q x

/-- The normalized wrapper and the original raw comparison agree at degree zero. -/
theorem extRightDerivedIso_zero_eq_normalized (adj : F ⊣ G) :
    letI : G.Additive := adj.right_adjoint_additive
    adj.extRightDerivedIso 0 = adj.normalizedExtRightDerivedIso 0 := by
  letI : G.Additive := adj.right_adjoint_additive
  letI : G.IsRightAdjoint := adj.isRightAdjoint
  apply Iso.ext
  ext Q x
  apply (AddCommGrpCat.mono_iff_injective (G.rightDerivedZeroIsoSelf.hom.app Q)).1 (by infer_instance)
  exact (adj.extRightDerivedIso_zero_apply Q x).trans
    (adj.normalizedExtRightDerivedIso_zero_apply Q x).symm

end CategoryTheory.Adjunction
