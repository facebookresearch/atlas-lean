/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.FunctorialInjectiveInt
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntComparison

/-!
# Functoriality of the actual injective Cartan–Eilenberg construction

Original integer cochain maps act on the actual constructed bicomplex in
the native opposite direction and preserve its original augmentation. The
existing comparison API gives actual native maps of the homology resolutions.
The native opposite-homology isomorphism retargets these resolutions to the
original cohomology objects and gives maps over the original cohomology map.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.ExactInjectiveResolutionFunctor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (D : ExactInjectiveResolutionFunctor C)

/-- The strict actual bicomplex map, in the original native opposite direction. -/
def cartanEilenbergMap {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    (D.cartanEilenberg B).bicomplex ⟶ (D.cartanEilenberg A).bicomplex :=
  D.toProjectiveResolutionFunctor.cartanEilenbergMap
    ((HomologicalComplex.opFunctor C (ComplexShape.up ℤ)).map f.op)

/-- Native opposite functoriality preserves the original identity. -/
@[simp]
theorem cartanEilenbergMap_id (A : CochainComplex C ℤ) :
    D.cartanEilenbergMap (𝟙 A) = 𝟙 (D.cartanEilenberg A).bicomplex := by
  simp only [cartanEilenbergMap, op_id, Functor.map_id,
    ExactProjectiveResolutionFunctor.cartanEilenbergMap_id]

/-- Composition is reversed only by the original native opposite. -/
@[reassoc]
theorem cartanEilenbergMap_comp {A B E : CochainComplex C ℤ} (f : A ⟶ B) (g : B ⟶ E) :
    D.cartanEilenbergMap (f ≫ g) = D.cartanEilenbergMap g ≫ D.cartanEilenbergMap f := by
  simp only [cartanEilenbergMap, op_comp, Functor.map_comp,
    ExactProjectiveResolutionFunctor.cartanEilenbergMap_comp]

/-- The actual construction retains the original addition of cochain maps. -/
theorem cartanEilenbergMap_add {A B : CochainComplex C ℤ} (f g : A ⟶ B) :
    D.cartanEilenbergMap (f + g) = D.cartanEilenbergMap f + D.cartanEilenbergMap g := by
  change D.toProjectiveResolutionFunctor.bicomplexFunctor.map
    ((HomologicalComplex.opFunctor C (ComplexShape.up ℤ)).map (f + g).op) = _
  rw [op_add, Functor.map_add, Functor.map_add] <;> rfl

/-- The actual native augmentation square holds for every original cochain map. -/
@[reassoc]
theorem cartanEilenbergMap_comp_aug {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    colZeroMap (D.cartanEilenbergMap f) ≫ (D.cartanEilenberg A).aug =
      (D.cartanEilenberg B).aug ≫
        (HomologicalComplex.opFunctor C (ComplexShape.up ℤ)).map f.op :=
  D.toProjectiveResolutionFunctor.cartanEilenbergMap_comp_aug
    ((HomologicalComplex.opFunctor C (ComplexShape.up ℤ)).map f.op)

/-- The existing actual-row comparison gives a native map of injective homology resolutions. -/
def nativeHomologyResolutionHom {A B : CochainComplex C ℤ} (f : A ⟶ B) (p : ℤ) :
    InjectiveResolution.Hom ((D.cartanEilenberg A).homologyInjectiveResolution p)
      ((D.cartanEilenberg B).homologyInjectiveResolution p)
      (homologyMap ((HomologicalComplex.opFunctor C (ComplexShape.up ℤ)).map f.op) p).unop :=
  (D.cartanEilenberg B).homologyInjectiveResolutionHom (D.cartanEilenberg A)
    ((HomologicalComplex.opFunctor C (ComplexShape.up ℤ)).map f.op)
    (D.cartanEilenbergMap f) (D.cartanEilenbergMap_comp_aug f) p

/-- The original opposite-homology comparison gives the actual cohomology square. -/
@[reassoc]
theorem originalHomologyMap_naturality {A B : CochainComplex C ℤ} (f : A ⟶ B) (p : ℤ) :
    (A.homologyOp p).unop.hom ≫
        (homologyMap ((HomologicalComplex.opFunctor C (ComplexShape.up ℤ)).map f.op) p).unop =
      homologyMap f p ≫ (B.homologyOp p).unop.hom := by
  have h := HomologicalComplex.homologyOp_hom_naturality f p
  have hu := congrArg (fun g : B.op.homology p ⟶ Opposite.op (A.homology p) => g.unop) h
  simpa only [unop_comp] using hu

/-- The actual selected homology row retargeted through native opposite homology
is a resolution of the original cohomology object, with unchanged resolution terms. -/
def homologyInjectiveResolution (A : CochainComplex C ℤ) (p : ℤ) :
    InjectiveResolution (A.homology p) where
  cocomplex := ((D.cartanEilenberg A).homologyInjectiveResolution p).cocomplex
  injective := ((D.cartanEilenberg A).homologyInjectiveResolution p).injective
  ι := (CochainComplex.single₀ C).map (A.homologyOp p).unop.hom ≫
    ((D.cartanEilenberg A).homologyInjectiveResolution p).ι
  quasiIso := quasiIso_comp _ _ (hφ := quasiIso_of_isIso _)
    (hφ' := ((D.cartanEilenberg A).homologyInjectiveResolution p).quasiIso)

/-- The actual row map is a native injective-resolution morphism over the
original cohomology map, with its augmentation square proved from native duality. -/
def homologyInjectiveResolutionHom {A B : CochainComplex C ℤ} (f : A ⟶ B) (p : ℤ) :
    InjectiveResolution.Hom (D.homologyInjectiveResolution A p)
      (D.homologyInjectiveResolution B p) (homologyMap f p) where
  hom := (D.nativeHomologyResolutionHom f p).hom
  ι_f_zero_comp_hom_f_zero := by
    have h := (D.nativeHomologyResolutionHom f p).ι_f_zero_comp_hom_f_zero
    rw [CochainComplex.single₀_map_f_zero] at h
    change ((A.homologyOp p).unop.hom ≫
        ((D.cartanEilenberg A).homologyInjectiveResolution p).ι.f 0) ≫
          (D.nativeHomologyResolutionHom f p).hom.f 0 =
      homologyMap f p ≫ ((B.homologyOp p).unop.hom ≫
        ((D.cartanEilenberg B).homologyInjectiveResolution p).ι.f 0)
    rw [Category.assoc, h, ← Category.assoc, D.originalHomologyMap_naturality f p]
    simp only [Category.assoc]

end CategoryTheory.ExactInjectiveResolutionFunctor
