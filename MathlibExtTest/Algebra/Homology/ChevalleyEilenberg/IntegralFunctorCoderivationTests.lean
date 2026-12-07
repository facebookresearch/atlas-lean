/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoalgebraFunctorNaturality
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoalgebraTransportFunctor
public import Mathlib.Algebra.Lie.OfAssociative
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Abel

/-!
# Integral graded clients of functor and natural-isomorphism transport

The integer matrix Lie algebra on three indices has `[E₀₀,E₀₁]=E₀₁`.
Its degree-two CE boundary is nonzero. The signed coproduct has
opposite cross coefficients, and the tensor boundary on a degree-one
first factor uses the negative parity sign.

The natural comparison is negation at every object. Mathlib's
monoidal transport gives the receiving functor negative unit and
tensor comparisons. The transported coproduct therefore has cross
coefficients `−1` and `1`, and its counit reads `−1` on the scalar
unit. The same comparison is exercised on the native CE chain
comonoid. All coefficients are integral.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.SignedCoderivation
open scoped TensorProduct ModuleCat.UniverseTensor

universe uA vA

namespace IntegralFunctorCoderivationTests

private def negativeIso {A : Type uA} [Category.{vA} A] [Preadditive A] (X : A) : X ≅ X where
  hom := -(𝟙 X)
  inv := -(𝟙 X)
  hom_inv_id := by
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, neg_neg]
  inv_hom_id := by
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, neg_neg]

private def negativeConjugationFunctor (A : Type uA) [Category.{vA} A] [Preadditive A] : A ⥤ A where
  obj X := X
  map {X Y} f := Iso.homCongr (negativeIso X) (negativeIso Y) f
  map_id X := by
    simp only [Iso.homCongr_apply, negativeIso, Preadditive.neg_comp,
      Preadditive.comp_neg, Category.id_comp, Category.comp_id, neg_neg]
  map_comp {X Y Z} f g := Iso.homCongr_comp (negativeIso X) (negativeIso Y) (negativeIso Z) f g

@[simp] private theorem negativeConjugationFunctor_map {A : Type uA} [Category.{vA} A]
    [Preadditive A] {X Y : A} (f : X ⟶ Y) : (negativeConjugationFunctor A).map f = f := by
  simp only [negativeConjugationFunctor, Iso.homCongr_apply, negativeIso,
    Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Category.comp_id, neg_neg]

private def negativeComparison (A : Type uA) [Category.{vA} A] [Preadditive A] :
    𝟭 A ≅ negativeConjugationFunctor A :=
  NatIso.ofComponents negativeIso (fun f => by
    change f ≫ -(𝟙 _) = -(𝟙 _) ≫ (negativeConjugationFunctor A).map f
    rw [negativeConjugationFunctor_map]
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, Category.id_comp])

@[simp] private theorem negativeComparison_hom {A : Type uA} [Category.{vA} A]
    [Preadditive A] (X : A) : (negativeComparison A).hom.app X = -(𝟙 X) := rfl

@[simp] private theorem negativeComparison_inv {A : Type uA} [Category.{vA} A]
    [Preadditive A] (X : A) : (negativeComparison A).inv.app X = -(𝟙 X) := rfl

private abbrev L := Matrix (Fin 3) (Fin 3) ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra

private abbrev E := ExteriorAlgebra ℤ L
private abbrev MC := ModuleCat.UniverseScalarRestriction.Modules.{0, 0} ℤ
private abbrev G := negativeConjugationFunctor MC
private abbrev e := negativeComparison MC
private abbrev model := ChevalleyEilenberg.canonicalModel ℤ L

local instance : G.Additive := Functor.additive_of_iso e
local instance : G.Monoidal := Functor.Monoidal.transport e
local instance : NatTrans.IsMonoidal e.hom := Functor.Monoidal.natTransIsMonoidal_of_transport e

private def x : L := fun i j => if i = 0 ∧ j = 0 then 1 else 0
private def y : L := fun i j => if i = 0 ∧ j = 1 then 1 else 0

private lemma bracket_xy : ⁅x, y⁆ = y := by decide
private lemma y_ne_zero : y ≠ 0 := by decide

private def generator (z : L) : ⋀[ℤ]^1 L := (exteriorPower.oneEquiv ℤ L).symm z
private def wedge : ⋀[ℤ]^2 L := exteriorPower.ιMulti ℤ 2 (Matrix.vecCons x (fun _ => y))

private lemma generator_coe (z : L) : (generator z : E) = ExteriorAlgebra.ι ℤ z := by
  change ExteriorAlgebra.ιMulti ℤ 1 (fun _ => z) = ExteriorAlgebra.ι ℤ z
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

private lemma generator_value (z : L) : exteriorPower.oneEquiv ℤ L (generator z) = z :=
  (exteriorPower.oneEquiv ℤ L).apply_symm_apply z

private lemma wedge_coe : (wedge : E) = ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y := by
  change ExteriorAlgebra.ιMulti ℤ 2 (Matrix.vecCons x (fun _ => y)) = _
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  change ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ιMulti ℤ 1 (fun _ => y) = _
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

private lemma boundary_wedge : ChevalleyEilenberg.boundary ℤ L (wedge : E) =
    -(generator y : E) := by
  rw [wedge_coe, ChevalleyEilenberg.boundary_ι_mul_ι, bracket_xy, generator_coe]

private def entry (i j : Fin 3) : L →ₗ[ℤ] ℤ where
  toFun a := a i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coordinate (i j : Fin 3) : E →ₗ[ℤ] ℤ :=
  (entry i j).comp ((exteriorPower.oneEquiv ℤ L).toLinearMap.comp
    (exteriorPower.projection ℤ L 1))

private def tensorCoordinate (i j k l : Fin 3) : E ⊗[ℤ] E →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map (coordinate i j) (coordinate k l))

private lemma coordinate_generator (i j : Fin 3) (z : L) :
    coordinate i j (generator z : E) = z i j := by
  rw [coordinate, LinearMap.comp_apply, LinearMap.comp_apply,
    exteriorPower.projection_subtype_apply, generator_value]
  rfl

private lemma coordinate_one (i j : Fin 3) : coordinate i j (1 : E) = 0 := by
  have h : exteriorPower.projection ℤ L 1 (1 : E) = 0 := by
    simpa only [ExteriorAlgebra.ιMulti_zero_apply] using
      exteriorPower.projection_ιMulti_ne ℤ L 1 0 (by decide) Fin.elim0
  simp only [coordinate, LinearMap.comp_apply, h, map_zero]

private lemma coordinate_wedge (i j : Fin 3) : coordinate i j (wedge : E) = 0 := by
  have h : exteriorPower.projection ℤ L 1 (wedge : E) = 0 :=
    exteriorPower.projection_eq_zero_of_mem ℤ L 1 2 (by decide) wedge wedge.property
  simp only [coordinate, LinearMap.comp_apply, h, map_zero]

private lemma tensorCoordinate_tmul (i j k l : Fin 3) (a b : E) :
    tensorCoordinate i j k l (a ⊗ₜ[ℤ] b) = coordinate i j a * coordinate k l b := by
  change TensorProduct.lid ℤ ℤ
    (TensorProduct.map (coordinate i j) (coordinate k l) (a ⊗ₜ[ℤ] b)) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  rfl

private lemma generator_y_ne_zero : (generator y : E) ≠ 0 := by
  intro h
  have hc := congrArg (coordinate 0 1) h
  rw [coordinate_generator, map_zero] at hc
  norm_num [y] at hc

private lemma boundary_wedge_nonzero : ChevalleyEilenberg.boundary ℤ L (wedge : E) ≠ 0 := by
  rw [boundary_wedge]
  exact neg_ne_zero.mpr generator_y_ne_zero

private lemma coproduct_wedge : ExteriorAlgebra.coproduct ℤ L (wedge : E) =
    (1 : E) ⊗ₜ[ℤ] (wedge : E) + (generator x : E) ⊗ₜ[ℤ] (generator y : E) -
      (generator y : E) ⊗ₜ[ℤ] (generator x : E) + (wedge : E) ⊗ₜ[ℤ] (1 : E) := by
  have hy : CliffordAlgebra.involute (generator y : E) = -(generator y : E) := by
    simpa only [pow_one, neg_one_smul] using
      ExteriorAlgebra.involute_of_mem_exteriorPower (A := ℤ) (M := L) (n := 1)
        (x := (generator y : E)) (generator y).property
  have hyι : CliffordAlgebra.involute (ExteriorAlgebra.ι ℤ y) = -ExteriorAlgebra.ι ℤ y := by
    simpa only [generator_coe] using hy
  rw [wedge_coe, ExteriorAlgebra.coproduct_ι_mul, ExteriorAlgebra.coproduct_ι,
    map_add, ExteriorAlgebra.signedInsertion_tmul, ExteriorAlgebra.signedInsertion_tmul]
  simp only [generator_coe, wedge_coe, mul_one, map_one, hyι, TensorProduct.neg_tmul]
  abel

private lemma coproduct_cross_xy :
    tensorCoordinate 0 0 0 1 (ExteriorAlgebra.coproduct ℤ L (wedge : E)) = 1 := by
  rw [coproduct_wedge]
  simp only [map_add, map_sub, tensorCoordinate_tmul, coordinate_one,
    coordinate_wedge, coordinate_generator]
  norm_num [x, y]

private lemma coproduct_cross_yx :
    tensorCoordinate 0 1 0 0 (ExteriorAlgebra.coproduct ℤ L (wedge : E)) = -1 := by
  rw [coproduct_wedge]
  simp only [map_add, map_sub, tensorCoordinate_tmul, coordinate_one,
    coordinate_wedge, coordinate_generator]
  norm_num [x, y]

private lemma tensorBoundary_odd_value :
    ChevalleyEilenberg.tensorBoundary ℤ L ((generator x : E) ⊗ₜ[ℤ] (wedge : E)) =
      (generator x : E) ⊗ₜ[ℤ] (generator y : E) := by
  rw [ChevalleyEilenberg.tensorBoundary_tmul, boundary_wedge]
  have hd : ChevalleyEilenberg.boundary ℤ L (generator x : E) = 0 := by
    rw [generator_coe, ChevalleyEilenberg.boundary_ι]
  have hγ : CliffordAlgebra.involute (generator x : E) = -(generator x : E) := by
    rw [generator_coe, CliffordAlgebra.involute_ι]
  rw [hd, hγ, TensorProduct.zero_tmul, zero_add, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, neg_neg]

private lemma transported_η : Functor.OplaxMonoidal.η G = -(𝟙 (𝟙_ MC)) := by
  rw [Functor.Monoidal.transport_η e]
  change -(𝟙 _) ≫ 𝟙 _ = -(𝟙 _)
  rw [Category.comp_id]

private lemma transported_δ (X Y : MC) : Functor.OplaxMonoidal.δ G X Y = -(𝟙 (X ⊗ Y)) := by
  rw [Functor.Monoidal.transport_δ e]
  change -(𝟙 _) ≫ 𝟙 _ ≫ (-(𝟙 X) ⊗ₘ -(𝟙 Y)) = -(𝟙 _)
  simp only [neg_tensor, tensor_neg, neg_neg, tensorHom_id, Category.comp_id]

private abbrev d := ChevalleyEilenberg.FunctorTransport.boundaryHom ℤ L
private abbrev γ := ChevalleyEilenberg.FunctorTransport.parityHom ℤ L
private abbrev Δ := ChevalleyEilenberg.FunctorTransport.coproductHom ℤ L
private abbrev ε := ChevalleyEilenberg.FunctorTransport.counitHom ℤ L

private lemma received_coproduct : G.map Δ ≫ Functor.OplaxMonoidal.δ G _ _ = -Δ := by
  rw [negativeConjugationFunctor_map, transported_δ, Preadditive.comp_neg, Category.comp_id]

private lemma received_counit : G.map ε ≫ Functor.OplaxMonoidal.η G = -ε := by
  rw [negativeConjugationFunctor_map, transported_η, Preadditive.comp_neg, Category.comp_id]

example : ⁅x, y⁆ = y ∧ y ≠ 0 := ⟨bracket_xy, y_ne_zero⟩

example : coordinate 0 1 ((G.map d).hom (wedge : E)) = -1 := by
  rw [negativeConjugationFunctor_map]
  change coordinate 0 1 (ChevalleyEilenberg.boundary ℤ L (wedge : E)) = -1
  rw [boundary_wedge, map_neg, coordinate_generator]
  norm_num [y]

example : (G.map d).hom (wedge : E) ≠ 0 := by
  rw [negativeConjugationFunctor_map]
  exact boundary_wedge_nonzero

example : (wedge : E) ≠ 0 := by
  intro h
  apply boundary_wedge_nonzero
  rw [h, map_zero]

example : G.map d ≫ G.map d = 0 :=
  ChevalleyEilenberg.FunctorTransport.mapped_boundary_square ℤ L G

example : G.map γ ≫ G.map d = -(G.map d ≫ G.map γ) :=
  ChevalleyEilenberg.FunctorTransport.mapped_boundary_odd ℤ L G

example : tensorCoordinate 0 0 0 1
    ((tensorEnd (G.map γ) (G.map d)).hom ((generator x : E) ⊗ₜ[ℤ] (wedge : E))) = 1 := by
  rw [negativeConjugationFunctor_map, negativeConjugationFunctor_map,
    ChevalleyEilenberg.FunctorTransport.tensorEnd_boundaryHom]
  change tensorCoordinate 0 0 0 1
    (ChevalleyEilenberg.tensorBoundary ℤ L ((generator x : E) ⊗ₜ[ℤ] (wedge : E))) = 1
  rw [tensorBoundary_odd_value, tensorCoordinate_tmul, coordinate_generator, coordinate_generator]
  norm_num [x, y]

example : tensorCoordinate 0 0 0 1
    ((G.map Δ ≫ Functor.OplaxMonoidal.δ G _ _).hom (wedge : E)) = -1 := by
  rw [received_coproduct]
  change tensorCoordinate 0 0 0 1 (-(ExteriorAlgebra.coproduct ℤ L (wedge : E))) = -1
  rw [map_neg, coproduct_cross_xy]

example : tensorCoordinate 0 1 0 0
    ((G.map Δ ≫ Functor.OplaxMonoidal.δ G _ _).hom (wedge : E)) = 1 := by
  rw [received_coproduct]
  change tensorCoordinate 0 1 0 0 (-(ExteriorAlgebra.coproduct ℤ L (wedge : E))) = 1
  rw [map_neg, coproduct_cross_yx, neg_neg]

example : ((G.map ε ≫ Functor.OplaxMonoidal.η G).hom (1 : E)).down = -1 := by
  rw [received_counit]
  change (-(ULift.up ((ExteriorAlgebra.algebraMapInv : E →ₐ[ℤ] ℤ) 1))).down = -1
  rw [map_one]
  rfl

example : (G.map ε ≫ Functor.OplaxMonoidal.η G).hom (generator y : E) = 0 := by
  rw [received_counit]
  change -(ULift.up ((ExteriorAlgebra.algebraMapInv : E →ₐ[ℤ] ℤ) (generator y : E))) = 0
  rw [generator_coe, ExteriorAlgebra.algebraMapInv_ι]
  rfl

example : G.map d ≫ (G.map ε ≫ Functor.OplaxMonoidal.η G) = 0 :=
  ChevalleyEilenberg.FunctorTransport.mapped_boundary_counit ℤ L G

example : G.map d ≫ (G.map Δ ≫ Functor.OplaxMonoidal.δ G _ _) =
    (G.map Δ ≫ Functor.OplaxMonoidal.δ G _ _) ≫ tensorEnd (G.map γ) (G.map d) :=
  ChevalleyEilenberg.FunctorTransport.mapped_boundary_comul ℤ L G

example : coordinate 0 1 ((e.hom.app (ChevalleyEilenberg.FunctorTransport.exteriorObject ℤ L)).hom
    (generator y : E)) = -1 := by
  change coordinate 0 1 (-(generator y : E)) = -1
  rw [map_neg, coordinate_generator]
  norm_num [y]

example : conjugate (e.app (ChevalleyEilenberg.FunctorTransport.exteriorObject ℤ L)) d = G.map d :=
  natIso_conjugate e d

example : (ChevalleyEilenberg.FunctorTransport.exteriorComparison ℤ e).hom ≫
      ChevalleyEilenberg.FunctorTransport.receivedCoproduct ℤ G =
    ChevalleyEilenberg.FunctorTransport.receivedCoproduct ℤ (𝟭 MC) ≫
      ((ChevalleyEilenberg.FunctorTransport.exteriorComparison ℤ e).hom ⊗ₘ
        (ChevalleyEilenberg.FunctorTransport.exteriorComparison ℤ e).hom) :=
  ChevalleyEilenberg.FunctorTransport.exteriorComparison_coproduct ℤ e

example : (ChevalleyEilenberg.FunctorTransport.receivedBoundary ℤ G).app model ≫
      (ChevalleyEilenberg.FunctorTransport.receivedCoproduct ℤ G).app model =
    (ChevalleyEilenberg.FunctorTransport.receivedCoproduct ℤ G).app model ≫
      (ChevalleyEilenberg.FunctorTransport.receivedTensorBoundary ℤ G).app model :=
  ChevalleyEilenberg.FunctorTransport.mapped_boundary_comul ℤ L G

section NativeChains

private abbrev CC := ChainComplex (ModuleCat.{0} ℤ) ℕ
private abbrev H := negativeConjugationFunctor CC
private abbrev eC := negativeComparison CC

local instance : CategoryTheory.Limits.HasFiniteBiproducts (ModuleCat.{0} ℤ) :=
  CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed (ModuleCat.{0} ℤ) :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{0, 0} (R := ℤ)
local instance : H.Additive := Functor.additive_of_iso eC
local instance : H.Monoidal := Functor.Monoidal.transport eC
local instance : NatTrans.IsMonoidal eC.hom := Functor.Monoidal.natTransIsMonoidal_of_transport eC

private abbrev receivedChain :=
  (ChevalleyEilenberg.CoalgebraTransport.receivedFunctor ℤ H).obj model

private lemma chain_η : Functor.OplaxMonoidal.η H = -(𝟙 (𝟙_ CC)) := by
  rw [Functor.Monoidal.transport_η eC]
  change -(𝟙 _) ≫ 𝟙 _ = -(𝟙 _)
  rw [Category.comp_id]

private lemma chain_δ (X Y : CC) : Functor.OplaxMonoidal.δ H X Y = -(𝟙 (X ⊗ Y)) := by
  rw [Functor.Monoidal.transport_δ eC]
  change -(𝟙 _) ≫ 𝟙 _ ≫ (-(𝟙 X) ⊗ₘ -(𝟙 Y)) = -(𝟙 _)
  simp only [neg_tensor, tensor_neg, neg_neg, tensorHom_id, Category.comp_id]

private lemma chain_coproduct : ComonObj.comul (X := receivedChain.X) =
    -(ChevalleyEilenberg.nativeComplexComul ℤ L) := by
  rw [ChevalleyEilenberg.CoalgebraTransport.receivedFunctor_comul,
    negativeConjugationFunctor_map, chain_δ, Preadditive.comp_neg, Category.comp_id]

private def realizedReceivedCoproduct (n : ℕ) (a : ⋀[ℤ]^n L) : E ⊗[ℤ] E :=
  (ExteriorAlgebra.tensorDegreeRealize ℤ L n).hom
    (((ComonObj.comul (X := receivedChain.X)).f n).hom a)

private lemma realizedReceivedCoproduct_eq (n : ℕ) (a : ⋀[ℤ]^n L) :
    realizedReceivedCoproduct n a = -(ExteriorAlgebra.coproduct ℤ L (a : E)) := by
  have h := ConcreteCategory.congr_hom (ExteriorAlgebra.gradedCoproduct_realize ℤ L n) a
  rw [realizedReceivedCoproduct, chain_coproduct]
  change (ExteriorAlgebra.tensorDegreeRealize ℤ L n).hom
    (-(((ChevalleyEilenberg.nativeComplexComul ℤ L).f n).hom a)) = _
  rw [map_neg]
  congr 1
  simpa only [ChevalleyEilenberg.nativeComplexComul_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_ofHom, Submodule.subtype_apply] using h

private abbrev unitCoordinate := HomologicalComplex.singleObjXSelf
  (ComplexShape.down ℕ) 0 (ModuleCat.of ℤ (ULift.{0} ℤ))
private def unitPoint : (ChevalleyEilenberg.nativeUnitComplex.{0, 0} ℤ).X 0 :=
  unitCoordinate.inv.hom (ULift.up 1)

example : (((ChevalleyEilenberg.CoalgebraTransport.receivedComparison ℤ eC).hom.app model).hom.f 2).hom
    wedge = -wedge := by
  change (-(𝟙 (ChevalleyEilenberg.chainObject ℤ L 2))).hom wedge = -wedge
  rfl

example : tensorCoordinate 0 0 0 1 (realizedReceivedCoproduct 2 wedge) = -1 := by
  rw [realizedReceivedCoproduct_eq, map_neg, coproduct_cross_xy]

example : tensorCoordinate 0 1 0 0 (realizedReceivedCoproduct 2 wedge) = 1 := by
  rw [realizedReceivedCoproduct_eq, map_neg, coproduct_cross_yx, neg_neg]

example : unitCoordinate.hom.hom
    (((H.map (ChevalleyEilenberg.nativeComplexCoaug ℤ L) ≫
      ComonObj.counit (X := receivedChain.X)).f 0).hom unitPoint) = ULift.up (-1 : ℤ) := by
  rw [ChevalleyEilenberg.CoalgebraTransport.receivedFunctor_counit,
    ChevalleyEilenberg.CoalgebraTransport.receivedCoaugmentation_counit, chain_η]
  change unitCoordinate.hom.hom (-unitPoint) = ULift.up (-1 : ℤ)
  rw [map_neg]
  change -(unitCoordinate.hom.hom (unitCoordinate.inv.hom (ULift.up 1))) = _
  rw [ModuleCat.hom_inv_apply]
  rfl

example : ((ChevalleyEilenberg.CoalgebraTransport.receivedCoaugmentationMap ℤ H model).hom) ≫
      ComonObj.comul (X := receivedChain.X) =
    ComonObj.comul (X := (H.mapComon.obj (ChevalleyEilenberg.CoalgebraTransport.unitCoalgebra ℤ)).X) ≫
      ((ChevalleyEilenberg.CoalgebraTransport.receivedCoaugmentationMap ℤ H model).hom ⊗ₘ
        (ChevalleyEilenberg.CoalgebraTransport.receivedCoaugmentationMap ℤ H model).hom) :=
  ChevalleyEilenberg.CoalgebraTransport.receivedCoaugmentation_comul ℤ H model

example : ((ChevalleyEilenberg.CoalgebraTransport.complexComparison ℤ).hom.app model).f 2 =
    𝟙 (ChevalleyEilenberg.chainObject ℤ L 2) :=
  ChevalleyEilenberg.CoalgebraTransport.complexIsoCanonical_hom_f ℤ model 2

end NativeChains

end IntegralFunctorCoderivationTests
