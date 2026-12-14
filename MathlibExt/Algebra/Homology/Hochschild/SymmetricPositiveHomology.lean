/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricPositiveRestriction
public import MathlibExt.Algebra.Homology.Functor
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Original algebra-linear positive shuffle maps on homology

Restriction of scalars preserves kernels and cokernels. Its existing homology
comparison therefore turns each actual semilinear coefficient chain map into an
algebra-linear homology map with the target restricted along the algebra morphism.
The raw projection and the original cycle-class projections remain in the diagrams.

The coefficient module need not be flat or projective. No preservation of injectives
or derived base-change comparison is used. All homology maps belong to the same
original raw and positive shuffle complexes constructed in the preceding modules.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory

universe u v₁ v₂ v₃ z

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable {k : Type u} [CommRing k]
  {A : Type v₁} [CommRing A] [Algebra k A]
  {B : Type v₂} [CommRing B] [Algebra k B]

local instance positiveRestrictionPreservesHomology (g : A →ₐ[k] B) :
    (ModuleCat.restrictScalars.{max u v₁ v₂ v₃ z} g.toRingHom).PreservesHomology := by
  infer_instance

variable {M N : Type (max u v₁ v₂ v₃ z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module B N]
  [SMulCommClass k A M] [SMulCommClass k B N]
  [IsScalarTower k A M] [IsScalarTower k B N]

/-- The raw coefficient map followed by the native restriction homology comparison. -/
def algebraRawHomologyMap (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    (algebraRawComplex k A M).homology n ⟶
      (ModuleCat.restrictScalars g.toRingHom).obj ((algebraRawComplex k B N).homology n) :=
  HomologicalComplex.homologyMap
      (algebraRawCoefficientMap.{u, v₁, v₂, max v₃ z} g f hf) n ≫
    (HomologicalComplex.mapHomologyFunctorIso n
      (ModuleCat.restrictScalars g.toRingHom)).hom.app (algebraRawComplex k B N)

/-- The positive quotient coefficient map with its original algebra-module homology target. -/
def algebraPositiveHomologyMap (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    (algebraPositiveQuotientComplex k A M).homology n ⟶
      (ModuleCat.restrictScalars g.toRingHom).obj
        ((algebraPositiveQuotientComplex k B N).homology n) :=
  HomologicalComplex.homologyMap
      (algebraPositiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf) n ≫
    (HomologicalComplex.mapHomologyFunctorIso n
      (ModuleCat.restrictScalars g.toRingHom)).hom.app (algebraPositiveQuotientComplex k B N)

/-- Homology retains the original raw-to-positive projection square. -/
@[reassoc]
theorem algebraPositiveHomologyMap_projection (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    HomologicalComplex.homologyMap (algebraRawPositiveProjection k A M) n ≫
        algebraPositiveHomologyMap g f hf n =
      algebraRawHomologyMap g f hf n ≫
        (ModuleCat.restrictScalars g.toRingHom).map
          (HomologicalComplex.homologyMap (algebraRawPositiveProjection k B N) n) := by
  let F := ModuleCat.restrictScalars.{max u v₁ v₂ v₃ z} g.toRingHom
  let G := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let H₁ := HomologicalComplex.homologyFunctor (ModuleCat.{max u v₁ v₂ v₃ z} A)
    (ComplexShape.down ℕ) n
  let H₂ := HomologicalComplex.homologyFunctor (ModuleCat.{max u v₁ v₂ v₃ z} B)
    (ComplexShape.down ℕ) n
  let p₁ := algebraRawPositiveProjection k A M
  let p₂ := algebraRawPositiveProjection k B N
  let r := algebraRawCoefficientMap.{u, v₁, v₂, max v₃ z} g f hf
  let q := algebraPositiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf
  let e := HomologicalComplex.mapHomologyFunctorIso n F
  have hp : p₁ ≫ q = r ≫ G.map p₂ := algebraPositiveQuotientMap_projection g f hf
  have hn : H₁.map (G.map p₂) ≫ e.hom.app (algebraPositiveQuotientComplex k B N) =
      e.hom.app (algebraRawComplex k B N) ≫ F.map (H₂.map p₂) :=
    e.hom.naturality p₂
  change H₁.map p₁ ≫ (H₁.map q ≫ e.hom.app _) =
    (H₁.map r ≫ e.hom.app _) ≫ F.map (H₂.map p₂)
  calc
    _ = H₁.map (p₁ ≫ q) ≫ e.hom.app _ := by
      rw [Functor.map_comp, Category.assoc]
    _ = H₁.map (r ≫ G.map p₂) ≫ e.hom.app _ := by rw [hp]
    _ = H₁.map r ≫ (H₁.map (G.map p₂) ≫ e.hom.app _) := by
      rw [Functor.map_comp, Category.assoc]
    _ = H₁.map r ≫ (e.hom.app _ ≫ F.map (H₂.map p₂)) := by rw [hn]
    _ = _ := (Category.assoc _ _ _).symm

private theorem restrictionHomologyMap_cycles (g : A →ₐ[k] B)
    (K : ChainComplex (ModuleCat.{max u v₁ v₂ v₃ z} A) ℕ)
    (L : ChainComplex (ModuleCat.{max u v₁ v₂ v₃ z} B) ℕ)
    (f : K ⟶ ((ModuleCat.restrictScalars g.toRingHom).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj L) (n : ℕ) :
    K.homologyπ n ≫
        (HomologicalComplex.homologyMap f n ≫
          (HomologicalComplex.mapHomologyFunctorIso n
            (ModuleCat.restrictScalars g.toRingHom)).hom.app L) =
      ShortComplex.cyclesMap
          ((HomologicalComplex.shortComplexFunctor (ModuleCat.{max u v₁ v₂ v₃ z} A)
            (ComplexShape.down ℕ) n).map f) ≫
        ((L.sc n).mapCyclesIso (ModuleCat.restrictScalars g.toRingHom)).hom ≫
        (ModuleCat.restrictScalars g.toRingHom).map (L.homologyπ n) := by
  let F := ModuleCat.restrictScalars.{max u v₁ v₂ v₃ z} g.toRingHom
  let t := (HomologicalComplex.shortComplexFunctor (ModuleCat.{max u v₁ v₂ v₃ z} A)
    (ComplexShape.down ℕ) n).map f
  let T := (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj L).sc n)
  change (K.sc n).homologyπ ≫
      (ShortComplex.homologyMap t ≫ ((L.sc n).mapHomologyIso F).hom) =
    ShortComplex.cyclesMap t ≫ ((L.sc n).mapCyclesIso F).hom ≫ F.map (L.sc n).homologyπ
  calc
    _ = ((K.sc n).homologyπ ≫ ShortComplex.homologyMap t) ≫
        ((L.sc n).mapHomologyIso F).hom := (Category.assoc _ _ _).symm
    _ = (ShortComplex.cyclesMap t ≫ T.homologyπ) ≫ ((L.sc n).mapHomologyIso F).hom := by
      rw [ShortComplex.homologyπ_naturality]
    _ = ShortComplex.cyclesMap t ≫ (T.homologyπ ≫ ((L.sc n).mapHomologyIso F).hom) :=
      Category.assoc _ _ _
    _ = _ := by rw [ShortComplex.homologyπ_comp_mapHomologyIso_hom]

/-- The positive homology map is read on the original cycle-class projection. -/
@[reassoc]
theorem algebraPositiveHomologyMap_homologyπ (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    (algebraPositiveQuotientComplex k A M).homologyπ n ≫
        algebraPositiveHomologyMap g f hf n =
      ShortComplex.cyclesMap
          ((HomologicalComplex.shortComplexFunctor (ModuleCat.{max u v₁ v₂ v₃ z} A)
            (ComplexShape.down ℕ) n).map
            (algebraPositiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf)) ≫
        (((algebraPositiveQuotientComplex k B N).sc n).mapCyclesIso
          (ModuleCat.restrictScalars g.toRingHom)).hom ≫
        (ModuleCat.restrictScalars g.toRingHom).map
          ((algebraPositiveQuotientComplex k B N).homologyπ n) := by
  exact restrictionHomologyMap_cycles g (algebraPositiveQuotientComplex k A M)
    (algebraPositiveQuotientComplex k B N)
    (algebraPositiveQuotientMap.{u, v₁, v₂, max v₃ z} g f hf) n

/-- The raw homology map retains the same original cycle and restriction charts. -/
@[reassoc]
theorem algebraRawHomologyMap_homologyπ (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m) (n : ℕ) :
    (algebraRawComplex k A M).homologyπ n ≫ algebraRawHomologyMap g f hf n =
      ShortComplex.cyclesMap
          ((HomologicalComplex.shortComplexFunctor (ModuleCat.{max u v₁ v₂ v₃ z} A)
            (ComplexShape.down ℕ) n).map
            (algebraRawCoefficientMap.{u, v₁, v₂, max v₃ z} g f hf)) ≫
        (((algebraRawComplex k B N).sc n).mapCyclesIso
          (ModuleCat.restrictScalars g.toRingHom)).hom ≫
        (ModuleCat.restrictScalars g.toRingHom).map ((algebraRawComplex k B N).homologyπ n) := by
  exact restrictionHomologyMap_cycles g (algebraRawComplex k A M)
    (algebraRawComplex k B N) (algebraRawCoefficientMap.{u, v₁, v₂, max v₃ z} g f hf) n

end ModuleCat.Algebra.Hochschild.Symmetric
