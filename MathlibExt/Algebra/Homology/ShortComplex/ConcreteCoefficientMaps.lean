/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Actual coefficient maps on concrete short-complex homology

The kernel and quotient are the native concrete left homology data. Their
maps are fixed by the original middle coefficient map and quotient projection.
The resulting chart is natural for every short-complex morphism, including
maps with nonzero coefficient kernels.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R]
variable {S T U : ShortComplex (ModuleCat.{v} R)}

/-- The actual map between the concrete kernels of the outgoing differentials. -/
abbrev moduleCatConcreteKernelMap (f : S ⟶ T) :
    S.moduleCatLeftHomologyData.K ⟶ T.moduleCatLeftHomologyData.K :=
  cyclesMap' f S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData

/-- The actual factor map between the concrete kernel quotients. -/
abbrev moduleCatConcreteHomologyMap (f : S ⟶ T) :
    S.moduleCatLeftHomologyData.H ⟶ T.moduleCatLeftHomologyData.H :=
  leftHomologyMap' f S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData

@[reassoc]
lemma moduleCatConcreteKernelMap_i (f : S ⟶ T) :
    moduleCatConcreteKernelMap f ≫ T.moduleCatLeftHomologyData.i =
      S.moduleCatLeftHomologyData.i ≫ f.τ₂ :=
  cyclesMap'_i f S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData

/-- Kernel coordinates retain the actual middle coefficient morphism. -/
@[simp]
lemma moduleCatConcreteKernelMap_apply (f : S ⟶ T)
    (x : LinearMap.ker S.g.hom) :
    ((moduleCatConcreteKernelMap f).hom x).val = f.τ₂.hom x.val := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg
      (fun a : S.moduleCatLeftHomologyData.K ⟶ T.X₂ => a.hom x)
      (moduleCatConcreteKernelMap_i f)

@[reassoc]
lemma moduleCatConcreteHomologyMap_π (f : S ⟶ T) :
    S.moduleCatLeftHomologyData.π ≫ moduleCatConcreteHomologyMap f =
      moduleCatConcreteKernelMap f ≫ T.moduleCatLeftHomologyData.π :=
  leftHomologyπ_naturality' f S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData

/-- The quotient coordinate law follows from the native projection square. -/
lemma moduleCatConcreteHomologyMap_mkQ (f : S ⟶ T)
    (x : LinearMap.ker S.g.hom) :
    (moduleCatConcreteHomologyMap f).hom (S.moduleCatToCycles.range.mkQ x) =
      T.moduleCatToCycles.range.mkQ ((moduleCatConcreteKernelMap f).hom x) := by
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg
      (fun a : S.moduleCatLeftHomologyData.K ⟶ T.moduleCatLeftHomologyData.H => a.hom x)
      (moduleCatConcreteHomologyMap_π f)

/-- The actual short-complex homology chart is coefficient natural. -/
@[reassoc]
lemma moduleCatHomologyIso_naturality (f : S ⟶ T) :
    homologyMap f ≫ T.moduleCatHomologyIso.hom =
      S.moduleCatHomologyIso.hom ≫ moduleCatConcreteHomologyMap f :=
  (LeftHomologyData.leftHomologyIso_hom_naturality f
    S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData).symm

@[simp]
lemma moduleCatConcreteKernelMap_id (S : ShortComplex (ModuleCat.{v} R)) :
    moduleCatConcreteKernelMap (𝟙 S) = 𝟙 S.moduleCatLeftHomologyData.K :=
  cyclesMap'_id _

@[simp]
lemma moduleCatConcreteHomologyMap_id (S : ShortComplex (ModuleCat.{v} R)) :
    moduleCatConcreteHomologyMap (𝟙 S) = 𝟙 S.moduleCatLeftHomologyData.H :=
  leftHomologyMap'_id _

lemma moduleCatConcreteKernelMap_comp (f : S ⟶ T) (g : T ⟶ U) :
    moduleCatConcreteKernelMap (f ≫ g) =
      moduleCatConcreteKernelMap f ≫ moduleCatConcreteKernelMap g :=
  cyclesMap'_comp f g S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData
    U.moduleCatLeftHomologyData

lemma moduleCatConcreteHomologyMap_comp (f : S ⟶ T) (g : T ⟶ U) :
    moduleCatConcreteHomologyMap (f ≫ g) =
      moduleCatConcreteHomologyMap f ≫ moduleCatConcreteHomologyMap g :=
  leftHomologyMap'_comp f g S.moduleCatLeftHomologyData T.moduleCatLeftHomologyData
    U.moduleCatLeftHomologyData

/-- Concrete kernel quotients as a functor on short complexes of modules. -/
def moduleCatConcreteHomologyFunctor :
    ShortComplex (ModuleCat.{v} R) ⥤ ModuleCat.{v} R where
  obj S := S.moduleCatLeftHomologyData.H
  map f := moduleCatConcreteHomologyMap f
  map_id S := moduleCatConcreteHomologyMap_id S
  map_comp f g := moduleCatConcreteHomologyMap_comp f g

/-- The native homology functor and concrete coefficient quotient agree naturally. -/
def moduleCatHomologyNatIso :
    homologyFunctor (ModuleCat.{v} R) ≅ moduleCatConcreteHomologyFunctor :=
  NatIso.ofComponents (fun S => S.moduleCatHomologyIso)
    (fun f => moduleCatHomologyIso_naturality f)

/-- A concrete quotient class vanishes exactly when its coefficient is a boundary. -/
lemma moduleCatConcreteClass_eq_zero_iff (S : ShortComplex (ModuleCat.{v} R))
    (x : LinearMap.ker S.g.hom) :
    S.moduleCatToCycles.range.mkQ x = 0 ↔ x.val ∈ S.f.hom.range := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩

/-- Equality of quotient classes is the actual difference-by-a-boundary relation. -/
lemma moduleCatConcreteClass_eq_iff (S : ShortComplex (ModuleCat.{v} R))
    (x y : LinearMap.ker S.g.hom) :
    S.moduleCatToCycles.range.mkQ x = S.moduleCatToCycles.range.mkQ y ↔
      x.val - y.val ∈ S.f.hom.range := by
  rw [← sub_eq_zero, ← map_sub, moduleCatConcreteClass_eq_zero_iff]
  rfl

/-- The middle coefficient map sends each actual boundary to a target boundary. -/
lemma moduleCatConcreteKernelMap_boundary (f : S ⟶ T) (a : S.X₁) :
    (moduleCatConcreteKernelMap f).hom (S.moduleCatToCycles a) =
      T.moduleCatToCycles (f.τ₁.hom a) := by
  apply Subtype.ext
  rw [moduleCatConcreteKernelMap_apply]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun h : S.X₁ ⟶ T.X₂ => h.hom a) f.comm₁₂

end CategoryTheory.ShortComplex
