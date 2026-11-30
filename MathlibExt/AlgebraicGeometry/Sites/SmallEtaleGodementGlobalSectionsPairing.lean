/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua, Avocado
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleGodementCupProduct
public import MathlibExt.CategoryTheory.Abelian.CoaugmentationH0Comparison

/-!
# Global sections as degree-zero Godement classes

For an arbitrary scheme, global sections of an abelian coefficient sheaf map to degree-zero
Godement cycles by applying global sections to the monad unit. Projecting those actual cycles
to homology gives the canonical global-section class map.

This map is an isomorphism: the coaugmentation is exact and monic in degree zero, and global
sections preserve its kernel. The scheme and coefficient universes remain independent.
The class map is natural in coefficient morphisms and intertwines the degree-zero Godement
cup with the tensor pairing of global sections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe u w
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.DerivedSections

private theorem globalSectionUnit_closed (X : Scheme.{u})
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map
        ((smallEtaleGodementUnit.{u, w} X).app F) ≫
      (smallEtaleGodementSectionsComplex.{u, w} X F).d 0 1 = 0 := by
  let Γ := Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}
  change Γ.map ((smallEtaleGodementUnit.{u, w} X).app F) ≫
    Γ.map ((smallEtaleGodementCochainComplex.{u, w} X F).d 0 1) = 0
  rw [← Γ.map_comp, smallEtaleGodementUnit_d_zero, Γ.map_zero]

/-- Apply global sections to the Godement unit and lift its value to degree-zero cycles. -/
def smallEtaleGodementGlobalSectionCyclesMap (X : Scheme.{u})
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).obj F ⟶
      (smallEtaleGodementSectionsComplex.{u, w} X F).cycles 0 :=
  (smallEtaleGodementSectionsComplex.{u, w} X F).liftCycles
    ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map
      ((smallEtaleGodementUnit.{u, w} X).app F)) 1 (by simp)
    (globalSectionUnit_closed.{u, w} X F)

/-- The raw cycle underlying a global-section class is the actual image of the monad unit. -/
@[reassoc (attr := simp)]
theorem smallEtaleGodementGlobalSectionCyclesMap_iCycles (X : Scheme.{u})
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    smallEtaleGodementGlobalSectionCyclesMap.{u, w} X F ≫
      (smallEtaleGodementSectionsComplex.{u, w} X F).iCycles 0 =
        (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map
          ((smallEtaleGodementUnit.{u, w} X).app F) := by
  exact HomologicalComplex.liftCycles_i _ _ _ _ _

/-- Preserving the kernel of the monic coaugmentation identifies global sections with cycles. -/
instance smallEtaleGodementGlobalSectionCyclesMap_isIso (X : Scheme.{u})
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    IsIso (smallEtaleGodementGlobalSectionCyclesMap.{u, w} X F) := by
  let Γ := Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}
  let K := smallEtaleGodementCochainComplex.{u, w} X F
  let C := smallEtaleGodementSectionsComplex.{u, w} X F
  let η : F ⟶ K.X 0 := (smallEtaleGodementUnit.{u, w} X).app F
  let ι := smallEtaleGodementCochainCoaugmentation.{u, w} X F
  have hη : Mono (ι.f 0) := by
    simpa only [ι, smallEtaleGodementCochainCoaugmentation_f_zero] using
      (smallEtaleGodementUnit_mono.{u, w} X F)
  let : PreservesLimit (parallelPair (K.d 0 1) 0) Γ := inferInstance
  have hS : (ShortComplex.mk (ι.f 0) (K.d 0 1)
      (by rw [ι.comm 0 1, HomologicalComplex.single_obj_d, zero_comp])).Exact := by
    simpa only [ι, smallEtaleGodementCochainCoaugmentation_f_zero] using
      (smallEtaleGodementCochainCoaugmentation_exact.{u, w} X F)
  have hmap : IsIso (Γ.mappedCoaugmentationCycle K ι) :=
    Γ.mappedCoaugmentationCycle_isIso K ι hS hη
  change IsIso (C.liftCycles (Γ.map η) 1 (by simp)
    (globalSectionUnit_closed.{u, w} X F))
  simpa only [CategoryTheory.Functor.mappedCoaugmentationCycle, ι,
    smallEtaleGodementCochainCoaugmentation_f_zero] using hmap

/-- The degree-zero Godement class of a global section is its unit-created cycle projection. -/
def smallEtaleGodementGlobalSectionClassMap (X : Scheme.{u})
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).obj F ⟶
      (smallEtaleGodementSectionsComplex.{u, w} X F).homology 0 :=
  smallEtaleGodementGlobalSectionCyclesMap.{u, w} X F ≫
    (smallEtaleGodementSectionsComplex.{u, w} X F).homologyπ 0

/-- Global sections identify with degree-zero Godement homology through the coaugmentation. -/
instance smallEtaleGodementGlobalSectionClassMap_isIso (X : Scheme.{u})
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    IsIso (smallEtaleGodementGlobalSectionClassMap.{u, w} X F) := by
  dsimp only [smallEtaleGodementGlobalSectionClassMap]
  infer_instance

/-- The global-section to Godement `H⁰` isomorphism has the already constructed class map. -/
def smallEtaleGodementGlobalSectionsH0Iso (X : Scheme.{u})
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).obj F ≅
      (smallEtaleGodementSectionsComplex.{u, w} X F).homology 0 :=
  asIso (smallEtaleGodementGlobalSectionClassMap.{u, w} X F)

/-- A coefficient map commutes with the actual unit-created global-section cycle. -/
@[reassoc]
theorem smallEtaleGodementGlobalSectionCyclesMap_naturality (X : Scheme.{u})
    {F F' : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}} (f : F ⟶ F') :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map f ≫
      smallEtaleGodementGlobalSectionCyclesMap.{u, w} X F' =
        smallEtaleGodementGlobalSectionCyclesMap.{u, w} X F ≫
          HomologicalComplex.cyclesMap (smallEtaleGodementSectionsMap.{u, w} X f) 0 := by
  let Γ := Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}
  let A := smallEtaleGodementCochainComplex.{u, w} X F
  let B := smallEtaleGodementCochainComplex.{u, w} X F'
  let η := smallEtaleGodementCochainCoaugmentation.{u, w} X F
  let η' := smallEtaleGodementCochainCoaugmentation.{u, w} X F'
  let φ : A ⟶ B := (alternatingCofaceMapComplex _).map
    ((Monad.coresolutionFunctor (smallEtaleGodementMonad.{u, w} X)).map f)
  have hsquare : η.f 0 ≫ φ.f 0 = f ≫ η'.f 0 := by
    simp only [η, η', smallEtaleGodementCochainCoaugmentation_f_zero]
    change (smallEtaleGodementUnit.{u, w} X).app F ≫
      ((Monad.coresolutionFunctor (smallEtaleGodementMonad.{u, w} X)).map f).app
        (SimplexCategory.mk 0) = f ≫ (smallEtaleGodementUnit.{u, w} X).app F'
    rw [Monad.coresolutionFunctor_map_app]
    exact ((smallEtaleGodementUnit.{u, w} X).naturality f).symm
  have h := Γ.mappedCoaugmentationCycle_naturality A B η η' f φ hsquare
  simpa only [smallEtaleGodementGlobalSectionCyclesMap,
    CategoryTheory.Functor.mappedCoaugmentationCycle, η, η',
    smallEtaleGodementCochainCoaugmentation_f_zero, smallEtaleGodementSectionsMap] using h

/-- The global-section class map is natural in coefficient sheaves. -/
@[reassoc]
theorem smallEtaleGodementGlobalSectionClassMap_naturality (X : Scheme.{u})
    {F F' : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}} (f : F ⟶ F') :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map f ≫
      smallEtaleGodementGlobalSectionClassMap.{u, w} X F' =
        smallEtaleGodementGlobalSectionClassMap.{u, w} X F ≫
          HomologicalComplex.homologyMap (smallEtaleGodementSectionsMap.{u, w} X f) 0 := by
  let Γ := Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}
  let A := smallEtaleGodementSectionsComplex.{u, w} X F
  let B := smallEtaleGodementSectionsComplex.{u, w} X F'
  let φ := smallEtaleGodementSectionsMap.{u, w} X f
  change Γ.map f ≫ (smallEtaleGodementGlobalSectionCyclesMap.{u, w} X F' ≫ B.homologyπ 0) =
    (smallEtaleGodementGlobalSectionCyclesMap.{u, w} X F ≫ A.homologyπ 0) ≫
      HomologicalComplex.homologyMap φ 0
  rw [← Category.assoc, smallEtaleGodementGlobalSectionCyclesMap_naturality,
    Category.assoc, ← HomologicalComplex.homologyπ_naturality, ← Category.assoc]

private theorem coresolutionTensorPairing_zero (X : Scheme.{u})
    (F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    smallEtaleGodementCoresolutionTensorPairing.{u, w} X F G 0 =
      smallEtaleGodementTensorPairing.{u, w} X F G := by
  dsimp only [smallEtaleGodementCoresolutionTensorPairing,
    smallEtaleGodementPowerTensorPairing, Monad.coresolutionObjIso]
  change smallEtaleTensorSheafMap.{u, w} X (𝟙 _) (𝟙 _) ≫
      (𝟙 _ ≫ smallEtaleGodementTensorPairing.{u, w} X F G) ≫ 𝟙 _ = _
  rw [smallEtaleTensorSheafMap_id, Category.id_comp, Category.id_comp, Category.comp_id]

private theorem cochainCup_zero (X : Scheme.{u})
    (F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    smallEtaleGodementCochainCup.{u, w} X F G 0 0 =
      smallEtaleGammaTensorMap.{u, w} X
          ((smallEtaleGodement.{u, w} X).obj F) ((smallEtaleGodement.{u, w} X).obj G) ≫
        (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map
          (smallEtaleGodementTensorPairing.{u, w} X F G) := by
  have hf : AlgebraicTopology.AlexanderWhitney.frontInclusion 0 0 0 rfl =
      𝟙 (SimplexCategory.mk 0) := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hg : AlgebraicTopology.AlexanderWhitney.backInclusion 0 0 0 rfl =
      𝟙 (SimplexCategory.mk 0) := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  dsimp only [smallEtaleGodementCochainCup]
  rw [hf, hg]
  simp only [Functor.map_id]
  rw [TensorProduct.map_id]
  change 𝟙 _ ≫ _ ≫ _ = _
  rw [Category.id_comp, coresolutionTensorPairing_zero]

/-- At degree zero, the cochain cup of two unit-created sections is the unit of their tensor. -/
theorem smallEtaleGodementGlobalSectionUnit_cup (X : Scheme.{u})
    (F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map
        ((smallEtaleGodementUnit.{u, w} X).app F) ⊗ₘ
      (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map
        ((smallEtaleGodementUnit.{u, w} X).app G)) ≫
      smallEtaleGodementCochainCup.{u, w} X F G 0 0 =
        smallEtaleGammaTensorMap.{u, w} X F G ≫
          (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map
            ((smallEtaleGodementUnit.{u, w} X).app (smallEtaleTensorSheaf.{u, w} X F G)) := by
  let Γ := Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}
  let ηF := (smallEtaleGodementUnit.{u, w} X).app F
  let ηG := (smallEtaleGodementUnit.{u, w} X).app G
  have h := smallEtaleGammaTensorMap_naturality.{u, w} X ηF ηG
  change (Γ.map ηF ⊗ₘ Γ.map ηG) ≫
      smallEtaleGammaTensorMap.{u, w} X
        ((smallEtaleGodement.{u, w} X).obj F) ((smallEtaleGodement.{u, w} X).obj G) =
        smallEtaleGammaTensorMap.{u, w} X F G ≫
          Γ.map (smallEtaleTensorSheafMap.{u, w} X ηF ηG) at h
  rw [cochainCup_zero, ← Category.assoc, h, Category.assoc, ← Γ.map_comp,
    smallEtaleGodementTensorPairing_unit]

/-- Pairing the actual global-section cycles gives the global-section cycle of their tensor. -/
theorem smallEtaleGodementGlobalSectionCyclesMap_pair (X : Scheme.{u})
    (F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    (smallEtaleGodementGlobalSectionCyclesMap.{u, w} X F ⊗ₘ
      smallEtaleGodementGlobalSectionCyclesMap.{u, w} X G) ≫
        (smallEtaleGodementGradedPairing.{u, w} X F G).pairCycles 0 0 =
          smallEtaleGammaTensorMap.{u, w} X F G ≫
            smallEtaleGodementGlobalSectionCyclesMap.{u, w} X
              (smallEtaleTensorSheaf.{u, w} X F G) := by
  let D := smallEtaleGodementSectionsComplex.{u, w} X (smallEtaleTensorSheaf.{u, w} X F G)
  apply (cancel_mono (D.iCycles 0)).1
  rw [Category.assoc, HomologicalComplex.CochainGradedPairing.pairCycles_i,
    ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    smallEtaleGodementGlobalSectionCyclesMap_iCycles,
    smallEtaleGodementGlobalSectionCyclesMap_iCycles,
    smallEtaleGodementGradedPairing_pair,
    Category.assoc, smallEtaleGodementGlobalSectionCyclesMap_iCycles]
  exact smallEtaleGodementGlobalSectionUnit_cup.{u, w} X F G

/-- The `H⁰` cup of global-section classes is the class of the tensor of their global sections. -/
theorem smallEtaleGodementGlobalSectionClassMap_cup (X : Scheme.{u})
    (F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    (smallEtaleGodementGlobalSectionClassMap.{u, w} X F ⊗ₘ
      smallEtaleGodementGlobalSectionClassMap.{u, w} X G) ≫
        smallEtaleGodementHomologyCup.{u, w} X F G 0 0 =
          smallEtaleGammaTensorMap.{u, w} X F G ≫
            smallEtaleGodementGlobalSectionClassMap.{u, w} X
              (smallEtaleTensorSheaf.{u, w} X F G) := by
  dsimp only [smallEtaleGodementGlobalSectionClassMap]
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
    smallEtaleGodementHomologyCup_pi, ← Category.assoc,
    smallEtaleGodementGlobalSectionCyclesMap_pair, Category.assoc]

/-- Decoding the `H⁰` cup by its coaugmentation coordinate gives the global-section tensor. -/
theorem smallEtaleGodementGlobalSectionsH0Iso_cup (X : Scheme.{u})
    (F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}) :
    ((smallEtaleGodementGlobalSectionsH0Iso.{u, w} X F).hom ⊗ₘ
      (smallEtaleGodementGlobalSectionsH0Iso.{u, w} X G).hom) ≫
        smallEtaleGodementHomologyCup.{u, w} X F G 0 0 ≫
          (smallEtaleGodementGlobalSectionsH0Iso.{u, w} X
            (smallEtaleTensorSheaf.{u, w} X F G)).inv =
              smallEtaleGammaTensorMap.{u, w} X F G := by
  change (_ ⊗ₘ _) ≫ smallEtaleGodementHomologyCup.{u, w} X F G 0 0 ≫
      (asIso (smallEtaleGodementGlobalSectionClassMap.{u, w} X
        (smallEtaleTensorSheaf.{u, w} X F G))).inv = _
  rw [← Category.assoc, smallEtaleGodementGlobalSectionClassMap_cup, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

/-- Changing either coefficient sheaf commutes with pairing its global-section classes. -/
theorem smallEtaleGodementGlobalSectionClassMap_cup_naturality (X : Scheme.{u})
    {F F' G G' : Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}}
    (f : F ⟶ F') (g : G ⟶ G') :
    (((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map f ⊗ₘ
      (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).map g) ≫
      (smallEtaleGodementGlobalSectionClassMap.{u, w} X F' ⊗ₘ
        smallEtaleGodementGlobalSectionClassMap.{u, w} X G')) ≫
          smallEtaleGodementHomologyCup.{u, w} X F' G' 0 0 =
      ((smallEtaleGodementGlobalSectionClassMap.{u, w} X F ⊗ₘ
        smallEtaleGodementGlobalSectionClassMap.{u, w} X G) ≫
          smallEtaleGodementHomologyCup.{u, w} X F G 0 0) ≫
        HomologicalComplex.homologyMap
          (smallEtaleGodementSectionsMap.{u, w} X (smallEtaleTensorSheafMap.{u, w} X f g))
          0 := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom,
    smallEtaleGodementGlobalSectionClassMap_naturality,
    smallEtaleGodementGlobalSectionClassMap_naturality,
    ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
    smallEtaleGodementHomologyCup_naturality, ← Category.assoc]

end AlgebraicGeometry.Scheme.DerivedSections
