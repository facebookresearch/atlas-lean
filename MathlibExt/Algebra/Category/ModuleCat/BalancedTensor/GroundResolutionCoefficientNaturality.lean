/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundResolutionNaturality
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.DerivedAlong

/-!
# Coefficient variance for arbitrary-left-module Ext–Tor duality

An original right-module map induces the native balanced Tor coefficient
map. Under ground-injective duality its Ext map is precomposition on the
Hom coefficients. A map of injective ground targets induces actual
postcomposition. Both statements use the supplied projective resolution
of the arbitrary left module and the original tensor–Hom coordinates.
No coefficient flatness or coefficient projectivity is used.
-/

@[expose] public section
noncomputable section

universe uk uA v

open CategoryTheory CategoryTheory.Limits Opposite MulOpposite
open scoped ModuleCat.Algebra

namespace ModuleCat.BalancedTensor

variable (k : Type uk) [CommRing k] (A : Type uA) [Ring A] [Algebra k A]
  {N N' : ModuleCat.{max uk uA v} Aᵐᵒᵖ}
  (I : ModuleCat.{max uk uA v} k)

local instance groundCoefficientTensor_additive (Q : ModuleCat.{max uk uA v} Aᵐᵒᵖ) :
    (functor k A Q : ModuleCat.{max uk uA v} A ⥤ ModuleCat.{max uk uA v} k).Additive :=
  additive k A Q

/-- Precomposition by the already-native derived right-coefficient map. -/
def groundTorHomCoefficientMap (g : N ⟶ N') (X : ModuleCat.{max uk uA v} A) (n : ℕ) :
    ModuleCat.of k (((functor k A N').leftDerived n).obj X →ₗ[k] I) ⟶
      ModuleCat.of k (((functor k A N).leftDerived n).obj X →ₗ[k] I) :=
  ModuleCat.ofHom
    { toFun := fun a => a.comp ((groundCoefficientDerivedMap k g n).app X).hom
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- The actual ground target map on native Tor functionals. -/
def groundTorHomTargetMap (N : ModuleCat.{max uk uA v} Aᵐᵒᵖ)
    {I' : ModuleCat.{max uk uA v} k} (h : I ⟶ I')
    (X : ModuleCat.{max uk uA v} A) (n : ℕ) :
    ModuleCat.of k (((functor k A N).leftDerived n).obj X →ₗ[k] I) ⟶
      ModuleCat.of k (((functor k A N).leftDerived n).obj X →ₗ[k] I') :=
  ModuleCat.ofHom
    { toFun := fun a => h.hom.comp a
      map_add' a b := by ext t; exact h.hom.map_add _ _
      map_smul' r a := by ext t; exact h.hom.map_smul _ _ }

variable {X : ModuleCat.{max uk uA v} A} (P : ProjectiveResolution X)

/-- Resolution cochain duality converts native tensor coefficient
covariance into the actual left Hom-coefficient precomposition. -/
@[reassoc] theorem groundResolutionDualCochainIso_naturality_coefficient
    (g : N ⟶ N') :
    P.linearYonedaCoefficientMap k (rightCoefficientHomPrecomp k A g I) ≫
        (groundResolutionDualCochainIso k A N I P).hom =
      (groundResolutionDualCochainIso k A N' I P).hom ≫
        HomologicalComplex.linearDualMap k (ModuleCat.{max uk uA v} k) I
          (ComplexShape.down ℕ) (groundBalancedCoefficientComplexMap k A N g P.complex) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext a
  apply ModuleCat.hom_ext
  apply TensorProduct.Balanced.hom_ext
  intro m x
  change (((groundResolutionDualCochainIso k A N I P).hom.f n).hom
      (a ≫ rightCoefficientHomPrecomp k A g I)).hom
        (TensorProduct.Balanced.mk k A N (P.complex.X n) m x) =
    (((groundResolutionDualCochainIso k A N' I P).hom.f n).hom a).hom
      ((groundCoefficientComponent k A g (P.complex.X n)).hom
        (TensorProduct.Balanced.mk k A N (P.complex.X n) m x))
  rw [groundResolutionDualCochainIso_hom_f_mk, ModuleCat.comp_apply,
    rightCoefficientHomPrecomp_apply, groundCoefficientComponent_mk,
    groundResolutionDualCochainIso_hom_f_mk]

/-- Ground target covariance is original postcomposition on the two
native resolution Hom-complex models. -/
@[reassoc] theorem groundResolutionDualCochainIso_naturality_target
    (N : ModuleCat.{max uk uA v} Aᵐᵒᵖ)
    {I' : ModuleCat.{max uk uA v} k} (h : I ⟶ I') :
    P.linearYonedaCoefficientMap k (rightCoefficientHomPostcomp k A N h) ≫
        (groundResolutionDualCochainIso k A N I' P).hom =
      (groundResolutionDualCochainIso k A N I P).hom ≫
        HomologicalComplex.linearDualTargetMap k (ModuleCat.{max uk uA v} k) I
          (ComplexShape.down ℕ) h
          (((functor k A N).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext a
  apply ModuleCat.hom_ext
  apply TensorProduct.Balanced.hom_ext
  intro m x
  change (((groundResolutionDualCochainIso k A N I' P).hom.f n).hom
      (a ≫ rightCoefficientHomPostcomp k A N h)).hom
        (TensorProduct.Balanced.mk k A N (P.complex.X n) m x) =
    h.hom ((((groundResolutionDualCochainIso k A N I P).hom.f n).hom a).hom
      (TensorProduct.Balanced.mk k A N (P.complex.X n) m x))
  rw [groundResolutionDualCochainIso_hom_f_mk, ModuleCat.comp_apply,
    rightCoefficientHomPostcomp_apply, groundResolutionDualCochainIso_hom_f_mk]

variable [Injective I]

/-- The arbitrary-left-module Hom cohomology comparison has the actual
derived right-coefficient variance. -/
@[reassoc] theorem groundResolutionCohomologyIsoTorHom_naturality_coefficient
    (g : N ⟶ N') (n : ℕ) :
    HomologicalComplex.homologyMap
        (P.linearYonedaCoefficientMap k (rightCoefficientHomPrecomp k A g I)) n ≫
      (groundResolutionCohomologyIsoTorHom k A N I P n).hom =
    (groundResolutionCohomologyIsoTorHom k A N' I P n).hom ≫
      groundTorHomCoefficientMap k A I g X n := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{max uk uA v} k) (ComplexShape.up ℕ) n
  let D := (linearYoneda k (ModuleCat.{max uk uA v} k)).obj I
  let a := H.map (P.linearYonedaCoefficientMap k (rightCoefficientHomPrecomp k A g I))
  let b := HomologicalComplex.homologyMap (groundBalancedCoefficientComplexMap k A N g P.complex) n
  let t := (groundCoefficientDerivedMap k g n).app X
  let e := P.isoLeftDerivedObj (functor k A N) n
  let e' := P.isoLeftDerivedObj (functor k A N') n
  let l := (ModuleCat.homLinearEquiv (S := k) :
    (((functor k A N).leftDerived n).obj X ⟶ I) ≃ₗ[k]
      (((functor k A N).leftDerived n).obj X →ₗ[k] I)).toModuleIso
  let l' := (ModuleCat.homLinearEquiv (S := k) :
    (((functor k A N').leftDerived n).obj X ⟶ I) ≃ₗ[k]
      (((functor k A N').leftDerived n).obj X →ₗ[k] I)).toModuleIso
  let d := H.mapIso (groundResolutionDualCochainIso k A N I P) ≪≫
    HomologicalComplex.linearDualHomologyIso k (ModuleCat.{max uk uA v} k) I
      (ComplexShape.down ℕ) (((functor k A N).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) n
  let d' := H.mapIso (groundResolutionDualCochainIso k A N' I P) ≪≫
    HomologicalComplex.linearDualHomologyIso k (ModuleCat.{max uk uA v} k) I
      (ComplexShape.down ℕ) (((functor k A N').mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) n
  have hC := congrArg H.map (groundResolutionDualCochainIso_naturality_coefficient k A I P g)
  have hD := HomologicalComplex.linearDualHomologyIso_naturality k
    (ModuleCat.{max uk uA v} k) I (ComplexShape.down ℕ)
    (groundBalancedCoefficientComplexMap k A N g P.complex) n
  have hRaw : a ≫ d.hom = d'.hom ≫ D.map b.op := by
    change a ≫ (H.map _ ≫ _) = (H.map _ ≫ _) ≫ _
    rw [← Category.assoc]
    rw [show a ≫ H.map (groundResolutionDualCochainIso k A N I P).hom =
      H.map (groundResolutionDualCochainIso k A N' I P).hom ≫ H.map _ from by
        simpa only [Functor.map_comp] using hC]
    rw [Category.assoc, hD]
    simp only [Category.assoc]
  have ht : t ≫ e'.hom = e.hom ≫ b := by
    have h := P.leftDerived_app_eq (groundCoefficientTransformation k A g) n
    change t = e.hom ≫ b ≫ e'.inv at h
    rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hT : D.map b.op ≫ D.map e.hom.op = D.map e'.hom.op ≫ D.map t.op := by
    simpa only [Quiver.Hom.op_comp, Functor.map_comp] using
      (congrArg (fun q => D.map q.op) ht).symm
  have hL : D.map t.op ≫ l.hom = l'.hom ≫ groundTorHomCoefficientMap k A I g X n := by
    apply ModuleCat.hom_ext
    ext h x
    rfl
  change a ≫ (d.hom ≫ D.map e.hom.op ≫ l.hom) =
    (d'.hom ≫ D.map e'.hom.op ≫ l'.hom) ≫ groundTorHomCoefficientMap k A I g X n
  calc
    _ = (a ≫ d.hom) ≫ D.map e.hom.op ≫ l.hom := by simp only [Category.assoc]
    _ = (d'.hom ≫ D.map b.op) ≫ D.map e.hom.op ≫ l.hom := by rw [hRaw]
    _ = d'.hom ≫ (D.map b.op ≫ D.map e.hom.op) ≫ l.hom := by simp only [Category.assoc]
    _ = d'.hom ≫ (D.map e'.hom.op ≫ D.map t.op) ≫ l.hom := by rw [hT]
    _ = (d'.hom ≫ D.map e'.hom.op) ≫ (D.map t.op ≫ l.hom) := by simp only [Category.assoc]
    _ = (d'.hom ≫ D.map e'.hom.op) ≫ (l'.hom ≫ groundTorHomCoefficientMap k A I g X n) := by rw [hL]
    _ = _ := by simp only [Category.assoc]

/-- Every original right coefficient morphism has the native Ext map
given by precomposition with its native balanced Tor coefficient map. -/
@[reassoc] theorem groundResolutionExtIsoTorHom_naturality_coefficient
    (g : N ⟶ N') (n : ℕ) :
    ((_root_.Ext k (ModuleCat.{max uk uA v} A) n).obj (op X)).map
        (rightCoefficientHomPrecomp k A g I) ≫
      (groundResolutionExtIsoTorHom k A N I P n).hom =
    (groundResolutionExtIsoTorHom k A N' I P n).hom ≫ groundTorHomCoefficientMap k A I g X n := by
  change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  rw [← Category.assoc, P.isoExt_naturality_coefficient,
    Category.assoc, groundResolutionCohomologyIsoTorHom_naturality_coefficient]
  simp only [Category.assoc]

/-- Covariance in an injective ground target is the original
postcomposition map on the native Tor functional, for any left module. -/
@[reassoc] theorem groundResolutionCohomologyIsoTorHom_naturality_target
    (N : ModuleCat.{max uk uA v} Aᵐᵒᵖ)
    {I' : ModuleCat.{max uk uA v} k} [Injective I'] (h : I ⟶ I') (n : ℕ) :
    HomologicalComplex.homologyMap
        (P.linearYonedaCoefficientMap k (rightCoefficientHomPostcomp k A N h)) n ≫
      (groundResolutionCohomologyIsoTorHom k A N I' P n).hom =
    (groundResolutionCohomologyIsoTorHom k A N I P n).hom ≫
      groundTorHomTargetMap k A I N h X n := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{max uk uA v} k) (ComplexShape.up ℕ) n
  let D := (linearYoneda k (ModuleCat.{max uk uA v} k)).obj I
  let D' := (linearYoneda k (ModuleCat.{max uk uA v} k)).obj I'
  let τ := (linearYoneda k (ModuleCat.{max uk uA v} k)).map h
  let K := ((functor k A N).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  let a := H.map (P.linearYonedaCoefficientMap k (rightCoefficientHomPostcomp k A N h))
  let e := P.isoLeftDerivedObj (functor k A N) n
  let l := (ModuleCat.homLinearEquiv (S := k) :
    (((functor k A N).leftDerived n).obj X ⟶ I) ≃ₗ[k]
      (((functor k A N).leftDerived n).obj X →ₗ[k] I)).toModuleIso
  let l' := (ModuleCat.homLinearEquiv (S := k) :
    (((functor k A N).leftDerived n).obj X ⟶ I') ≃ₗ[k]
      (((functor k A N).leftDerived n).obj X →ₗ[k] I')).toModuleIso
  let d := H.mapIso (groundResolutionDualCochainIso k A N I P) ≪≫
    HomologicalComplex.linearDualHomologyIso k (ModuleCat.{max uk uA v} k) I (ComplexShape.down ℕ) K n
  let d' := H.mapIso (groundResolutionDualCochainIso k A N I' P) ≪≫
    HomologicalComplex.linearDualHomologyIso k (ModuleCat.{max uk uA v} k) I' (ComplexShape.down ℕ) K n
  have hC := congrArg H.map (groundResolutionDualCochainIso_naturality_target k A I P N h)
  have hD := HomologicalComplex.linearDualHomologyIso_naturality_target k
    (ModuleCat.{max uk uA v} k) I (ComplexShape.down ℕ) h K n
  have hRaw : a ≫ d'.hom = d.hom ≫ τ.app (op (K.homology n)) := by
    change a ≫ (H.map _ ≫ _) = (H.map _ ≫ _) ≫ _
    rw [← Category.assoc]
    rw [show a ≫ H.map (groundResolutionDualCochainIso k A N I' P).hom =
      H.map (groundResolutionDualCochainIso k A N I P).hom ≫ H.map _ from by
        simpa only [Functor.map_comp] using hC]
    rw [Category.assoc, hD]
    simp only [Category.assoc]
  have hT : τ.app (op (K.homology n)) ≫ D'.map e.hom.op =
      D.map e.hom.op ≫ τ.app (op (((functor k A N).leftDerived n).obj X)) :=
    (τ.naturality e.hom.op).symm
  have hL : τ.app (op (((functor k A N).leftDerived n).obj X)) ≫ l'.hom =
      l.hom ≫ groundTorHomTargetMap k A I N h X n := by
    apply ModuleCat.hom_ext
    ext a t
    rfl
  change a ≫ (d'.hom ≫ D'.map e.hom.op ≫ l'.hom) =
    (d.hom ≫ D.map e.hom.op ≫ l.hom) ≫ groundTorHomTargetMap k A I N h X n
  calc
    _ = (a ≫ d'.hom) ≫ D'.map e.hom.op ≫ l'.hom := by simp only [Category.assoc]
    _ = (d.hom ≫ τ.app (op (K.homology n))) ≫ D'.map e.hom.op ≫ l'.hom := by rw [hRaw]
    _ = d.hom ≫ (τ.app (op (K.homology n)) ≫ D'.map e.hom.op) ≫ l'.hom := by
        simp only [Category.assoc]
    _ = d.hom ≫ (D.map e.hom.op ≫ τ.app (op (((functor k A N).leftDerived n).obj X))) ≫
        l'.hom := by rw [hT]
    _ = (d.hom ≫ D.map e.hom.op) ≫
        (τ.app (op (((functor k A N).leftDerived n).obj X)) ≫ l'.hom) := by simp only [Category.assoc]
    _ = (d.hom ≫ D.map e.hom.op) ≫ (l.hom ≫ groundTorHomTargetMap k A I N h X n) := by rw [hL]
    _ = _ := by simp only [Category.assoc]

/-- The actual first-variable Ext coefficient map for a ground target
morphism is postcomposition on the native Tor functional. -/
@[reassoc] theorem groundResolutionExtIsoTorHom_naturality_target
    (N : ModuleCat.{max uk uA v} Aᵐᵒᵖ)
    {I' : ModuleCat.{max uk uA v} k} [Injective I'] (h : I ⟶ I') (n : ℕ) :
    ((_root_.Ext k (ModuleCat.{max uk uA v} A) n).obj (op X)).map
        (rightCoefficientHomPostcomp k A N h) ≫
      (groundResolutionExtIsoTorHom k A N I' P n).hom =
    (groundResolutionExtIsoTorHom k A N I P n).hom ≫ groundTorHomTargetMap k A I N h X n := by
  change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  rw [← Category.assoc, P.isoExt_naturality_coefficient,
    Category.assoc, groundResolutionCohomologyIsoTorHom_naturality_target]
  simp only [Category.assoc]

/-- The two coefficient variances commute through actual ground-linear
composition, with the same native derived coefficient map. -/
theorem groundTorHomCoefficientMap_target_comm
    (g : N ⟶ N') {I' : ModuleCat.{max uk uA v} k} (h : I ⟶ I')
    (X : ModuleCat.{max uk uA v} A) (n : ℕ) :
    groundTorHomTargetMap k A I N' h X n ≫ groundTorHomCoefficientMap k A I' g X n =
      groundTorHomCoefficientMap k A I g X n ≫ groundTorHomTargetMap k A I N h X n := by
  apply ModuleCat.hom_ext
  ext a t
  rfl

end ModuleCat.BalancedTensor
