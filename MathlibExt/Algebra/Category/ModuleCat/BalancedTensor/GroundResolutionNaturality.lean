/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundResolutionDuality

/-!
# Left-module naturality and resolution independence of Ext–Tor duality

Every map of arbitrary left algebra modules induces its native Tor map
and the opposite Ext map. The ground-injective comparison identifies the
latter with precomposition by Tor. The proof uses the actual compatible
map between any two supplied projective resolutions.

In particular the resulting comparison is independent of the chosen
projective resolution. Its components define a natural isomorphism on
all left modules, with no free, flat or projective premise on either
coefficient variable.
-/

@[expose] public section
noncomputable section

universe uk uA v

open CategoryTheory CategoryTheory.Limits Opposite MulOpposite
open scoped ModuleCat.Algebra

namespace ModuleCat.BalancedTensor

variable (k : Type uk) [CommRing k] (A : Type uA) [Ring A] [Algebra k A]
  (N : ModuleCat.{max uk uA v} Aᵐᵒᵖ) (I : ModuleCat.{max uk uA v} k)

local instance groundNaturalityTensor_additive :
    (functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k).Additive :=
  additive k A N

/-- Precomposition with the native balanced Tor map of an original
left-module morphism. -/
def groundTorHomLeftMap {X Y : ModuleCat.{max uk uA v} A} (f : X ⟶ Y) (n : ℕ) :
    ModuleCat.of k (((functor k A N).leftDerived n).obj Y →ₗ[k] I) ⟶
      ModuleCat.of k (((functor k A N).leftDerived n).obj X →ₗ[k] I) :=
  ModuleCat.ofHom
    { toFun := fun a => a.comp (((functor k A N).leftDerived n).map f).hom
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

@[simp] theorem groundTorHomLeftMap_id (X : ModuleCat.{max uk uA v} A) (n : ℕ) :
    groundTorHomLeftMap k A N I (𝟙 X) n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  ext a t
  simp [groundTorHomLeftMap]

@[simp] theorem groundTorHomLeftMap_comp
    {X Y Z : ModuleCat.{max uk uA v} A} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    groundTorHomLeftMap k A N I (f ≫ g) n =
      groundTorHomLeftMap k A N I g n ≫ groundTorHomLeftMap k A N I f n := by
  apply ModuleCat.hom_ext
  ext a t
  simp [groundTorHomLeftMap, Functor.map_comp, ModuleCat.comp_apply]

/-- Actual Tor Hom as a contravariant functor of all left modules. -/
def groundTorHomLeftFunctor (n : ℕ) :
    (ModuleCat.{max uk uA v} A)ᵒᵖ ⥤ ModuleCat.{max uk uA v} k where
  obj X := ModuleCat.of k (((functor k A N).leftDerived n).obj (unop X) →ₗ[k] I)
  map f := groundTorHomLeftMap k A N I f.unop n
  map_id X := groundTorHomLeftMap_id k A N I (unop X) n
  map_comp f g := groundTorHomLeftMap_comp k A N I g.unop f.unop n

variable [Injective I]
  {X Y : ModuleCat.{max uk uA v} A}
  (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
  {f : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q f) (n : ℕ)

/-- Resolution Hom cohomology and Tor Hom have the same actual
contravariant left-module map. -/
@[reassoc] theorem groundResolutionCohomologyIsoTorHom_naturality :
    HomologicalComplex.homologyMap
        (ChainComplex.linearYonedaMap k (ModuleCat.{max uk uA v} A)
          (rightCoefficientHom k A N I) φ.hom) n ≫
      (groundResolutionCohomologyIsoTorHom k A N I P n).hom =
    (groundResolutionCohomologyIsoTorHom k A N I Q n).hom ≫
      groundTorHomLeftMap k A N I f n := by
  let F := (functor k A N : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k)
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{max uk uA v} k) (ComplexShape.up ℕ) n
  let D := (linearYoneda k (ModuleCat.{max uk uA v} k)).obj I
  let a := HomologicalComplex.homologyMap
    (ChainComplex.linearYonedaMap k (ModuleCat.{max uk uA v} A)
      (rightCoefficientHom k A N I) φ.hom) n
  let b := HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ.hom) n
  let c := (F.leftDerived n).map f
  let eP := P.isoLeftDerivedObj F n
  let eQ := Q.isoLeftDerivedObj F n
  let dP := H.mapIso (groundResolutionDualCochainIso k A N I P) ≪≫
    HomologicalComplex.linearDualHomologyIso k (ModuleCat.{max uk uA v} k) I
      (ComplexShape.down ℕ) ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) n
  let dQ := H.mapIso (groundResolutionDualCochainIso k A N I Q) ≪≫
    HomologicalComplex.linearDualHomologyIso k (ModuleCat.{max uk uA v} k) I
      (ComplexShape.down ℕ) ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex) n
  let lP := (ModuleCat.homLinearEquiv (S := k) :
    ((F.leftDerived n).obj X ⟶ I) ≃ₗ[k] ((F.leftDerived n).obj X →ₗ[k] I)).toModuleIso
  let lQ := (ModuleCat.homLinearEquiv (S := k) :
    ((F.leftDerived n).obj Y ⟶ I) ≃ₗ[k] ((F.leftDerived n).obj Y →ₗ[k] I)).toModuleIso
  have hC := congrArg (fun q => H.map q)
    (groundResolutionDualCochainIso_naturality k A N I P Q φ)
  have hD := HomologicalComplex.linearDualHomologyIso_naturality k
    (ModuleCat.{max uk uA v} k) I (ComplexShape.down ℕ)
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ.hom) n
  have hRaw : a ≫ dP.hom = dQ.hom ≫ D.map b.op := by
    change a ≫ (H.map _ ≫ _) = (H.map _ ≫ _) ≫ _
    rw [← Category.assoc]
    rw [show a ≫ H.map (groundResolutionDualCochainIso k A N I P).hom =
      H.map (groundResolutionDualCochainIso k A N I Q).hom ≫ H.map _ from by
        simpa only [Functor.map_comp] using hC]
    rw [Category.assoc, hD]
    simp only [Category.assoc]
  have hφ : φ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f := by
    simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  have hT : D.map b.op ≫ D.map eP.hom.op = D.map eQ.hom.op ≫ D.map c.op := by
    have h := congrArg (fun q => D.map q.op)
      (ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q φ.hom hφ F n)
    simpa only [Quiver.Hom.op_comp, Functor.map_comp] using h.symm
  have hL : D.map c.op ≫ lP.hom = lQ.hom ≫ groundTorHomLeftMap k A N I f n := by
    apply ModuleCat.hom_ext
    ext h t
    rfl
  change a ≫ (dP.hom ≫ D.map eP.hom.op ≫ lP.hom) =
    (dQ.hom ≫ D.map eQ.hom.op ≫ lQ.hom) ≫ groundTorHomLeftMap k A N I f n
  calc
    _ = (a ≫ dP.hom) ≫ D.map eP.hom.op ≫ lP.hom := by simp only [Category.assoc]
    _ = (dQ.hom ≫ D.map b.op) ≫ D.map eP.hom.op ≫ lP.hom := by rw [hRaw]
    _ = dQ.hom ≫ (D.map b.op ≫ D.map eP.hom.op) ≫ lP.hom := by simp only [Category.assoc]
    _ = dQ.hom ≫ (D.map eQ.hom.op ≫ D.map c.op) ≫ lP.hom := by rw [hT]
    _ = (dQ.hom ≫ D.map eQ.hom.op) ≫ (D.map c.op ≫ lP.hom) := by simp only [Category.assoc]
    _ = (dQ.hom ≫ D.map eQ.hom.op) ≫ (lQ.hom ≫ groundTorHomLeftMap k A N I f n) := by rw [hL]
    _ = _ := by simp only [Category.assoc]

/-- The native first-variable Ext map is actual precomposition by the
native balanced Tor map for any two chosen projective resolutions. -/
@[reassoc] theorem groundResolutionExtIsoTorHom_naturality :
    ((_root_.Ext k (ModuleCat.{max uk uA v} A) n).map f.op).app
        (rightCoefficientHom k A N I) ≫
      (groundResolutionExtIsoTorHom k A N I P n).hom =
    (groundResolutionExtIsoTorHom k A N I Q n).hom ≫ groundTorHomLeftMap k A N I f n := by
  change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  rw [← Category.assoc, ProjectiveResolution.isoExt_naturality_resolution,
    Category.assoc, groundResolutionCohomologyIsoTorHom_naturality]
  simp only [Category.assoc]

/-- The actual Ext–Tor isomorphism is independent of the supplied
projective resolution, by the genuine lift of the identity module map. -/
theorem groundResolutionExtIsoTorHom_eq
    {X : ModuleCat.{max uk uA v} A} (P Q : ProjectiveResolution X) (n : ℕ) :
    groundResolutionExtIsoTorHom k A N I P n = groundResolutionExtIsoTorHom k A N I Q n := by
  apply Iso.ext
  have h := groundResolutionExtIsoTorHom_naturality k A N I P Q
    (ProjectiveResolution.liftHom (𝟙 X) P Q) n
  simpa only [Functor.map_id, NatTrans.id_app, groundTorHomLeftMap_id,
    Category.id_comp, Category.comp_id] using h

/-- The resolution-independent comparison is natural on all left modules. -/
def groundExtTorHomNatIso (n : ℕ) :
    (_root_.Ext k (ModuleCat.{max uk uA v} A) n).flip.obj (rightCoefficientHom k A N I) ≅
      groundTorHomLeftFunctor k A N I n :=
  NatIso.ofComponents
    (fun X => groundResolutionExtIsoTorHom k A N I (projectiveResolution (unop X)) n)
    (fun f => groundResolutionExtIsoTorHom_naturality k A N I
      (projectiveResolution _) (projectiveResolution _)
      (ProjectiveResolution.liftHom f.unop _ _) n)

/-- Every original projective resolution computes the canonical natural
comparison, with the same actual native Ext and Tor endpoints. -/
theorem groundExtTorHomNatIso_app (X : ModuleCat.{max uk uA v} A)
    (P : ProjectiveResolution X) (n : ℕ) :
    (groundExtTorHomNatIso k A N I n).app (op X) =
      groundResolutionExtIsoTorHom k A N I P n :=
  groundResolutionExtIsoTorHom_eq k A N I (projectiveResolution X) P n

end ModuleCat.BalancedTensor
