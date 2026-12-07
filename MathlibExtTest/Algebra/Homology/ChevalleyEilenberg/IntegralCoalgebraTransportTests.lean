/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.Coalgebra
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoalgebraNative
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoalgebraNaturality
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoalgebraULift
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoalgebraWorkingHeight
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Matrix.Reindex
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Abel

/-!
# Integral matrix Lie chains, signed coproducts and carrier transport

The Lie algebra is the integer matrix algebra on two indices, with commutator
bracket. Its matrices `x=E₀₀` and `y=E₀₁` satisfy `[x,y]=y`. Thus the CE
boundary of `x∧y` is the nonzero vector `−y`.

The degree-one coproduct has the two unit/generator components. In degree two,
the cross components are `x⊗y−y⊗x`; integer entry detectors read `1` and `−1`.
The counit reads the degree-zero coaugmentation and kills degree one.

Simultaneous row and column exchange is a genuine Lie automorphism. Its lift
maps the carrier in world zero to a carrier in world one and moves `E₀₀` to
`E₁₁`. The common-height value and composition laws use this nonidentity map.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits ChevalleyEilenberg
open scoped TensorProduct ChevalleyEilenberg.LieLift ModuleCat.UniverseTensor

namespace IntegralCECoalgebraTransportTests

private abbrev L := Matrix (Fin 2) (Fin 2) ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra

private abbrev MC := ModuleCat.{0} ℤ
private abbrev C := (canonicalChainData ℤ L).complex
private abbrev E := ExteriorAlgebra ℤ L

local instance : MonoidalCategoryStruct MC :=
  ModuleCat.UniverseTensor.tensorStructure.{0, 0} (R := ℤ)
local instance : MonoidalCategory MC :=
  ModuleCat.UniverseTensor.monoidalCategory.{0, 0} (R := ℤ)
local instance : MonoidalPreadditive MC :=
  ModuleCat.UniverseTensor.monoidalPreadditive.{0, 0} (R := ℤ)
local instance : MonoidalLinear ℤ MC :=
  ModuleCat.UniverseTensor.monoidalLinear.{0, 0} (R := ℤ)
local instance : SymmetricCategory MC :=
  ModuleCat.UniverseTensor.symmetricCategory.{0, 0} (R := ℤ)
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{0, 0} (R := ℤ)
local instance : ComonObj C := nativeComonObj ℤ L

private def x : L := fun i j => if i = 0 ∧ j = 0 then 1 else 0
private def y : L := fun i j => if i = 0 ∧ j = 1 then 1 else 0
private def x' : L := fun i j => if i = 1 ∧ j = 1 then 1 else 0

private lemma bracket_xy : ⁅x, y⁆ = y := by decide
private lemma y_ne_zero : y ≠ 0 := by decide
private lemma x'_ne_x : x' ≠ x := by decide

private def generator (z : L) : ⋀[ℤ]^1 L := (exteriorPower.oneEquiv ℤ L).symm z
private def scalarOne : ⋀[ℤ]^0 L := exteriorPower.ιMulti ℤ 0 Fin.elim0
private def wedge : ⋀[ℤ]^2 L := exteriorPower.ιMulti ℤ 2 (Matrix.vecCons x (fun _ => y))

private lemma generator_value (z : L) : exteriorPower.oneEquiv ℤ L (generator z) = z :=
  (exteriorPower.oneEquiv ℤ L).apply_symm_apply z

private lemma generator_coe (z : L) : (generator z : E) = ExteriorAlgebra.ι ℤ z := by
  change ExteriorAlgebra.ιMulti ℤ 1 (fun _ => z) = ExteriorAlgebra.ι ℤ z
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

private lemma scalarOne_coe : (scalarOne : E) = 1 := by
  change ExteriorAlgebra.ιMulti ℤ 0 Fin.elim0 = (1 : E)
  simp only [ExteriorAlgebra.ιMulti_zero_apply]

private lemma wedge_coe : (wedge : E) = ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y := by
  change ExteriorAlgebra.ιMulti ℤ 2 (Matrix.vecCons x (fun _ => y)) = _
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  change ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ιMulti ℤ 1 (fun _ => y) = _
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

private lemma boundary_wedge : differential ℤ L 1 wedge = -generator y := by
  apply Subtype.ext
  rw [differential_coe, wedge_coe, boundary_ι_mul_ι, bracket_xy]
  exact congrArg Neg.neg (generator_coe y).symm

private lemma chain_boundary : (C.d 2 1).hom wedge = -generator y := by
  rw [ChainData.complex_d_succ]
  exact boundary_wedge

private def realizedComul (n : ℕ) (a : ⋀[ℤ]^n L) : E ⊗[ℤ] E :=
  (ExteriorAlgebra.tensorDegreeRealize ℤ L n).hom
    (((nativeComplexComul ℤ L).f n).hom a)

private lemma realizedComul_eq (n : ℕ) (a : ⋀[ℤ]^n L) :
    realizedComul n a = ExteriorAlgebra.coproduct ℤ L (a : E) := by
  have h := ConcreteCategory.congr_hom (ExteriorAlgebra.gradedCoproduct_realize ℤ L n) a
  simpa only [realizedComul, nativeComplexComul_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_ofHom, Submodule.subtype_apply] using h

private def component (p q n : ℕ) (a : ⋀[ℤ]^n L) : (⋀[ℤ]^p L) ⊗[ℤ] (⋀[ℤ]^q L) :=
  TensorProduct.map (exteriorPower.projection ℤ L p) (exteriorPower.projection ℤ L q)
    (realizedComul n a)

private lemma project_generator (z : L) :
    exteriorPower.projection ℤ L 1 (generator z : E) = generator z :=
  exteriorPower.projection_subtype_apply ℤ L 1 (generator z)

private lemma project_zero_generator (z : L) :
    exteriorPower.projection ℤ L 0 (generator z : E) = 0 :=
  exteriorPower.projection_eq_zero_of_mem ℤ L 0 1 (by decide) (generator z) (generator z).property

private lemma project_one_one : exteriorPower.projection ℤ L 1 (1 : E) = 0 := by
  simpa only [ExteriorAlgebra.ιMulti_zero_apply] using
    exteriorPower.projection_ιMulti_ne ℤ L 1 0 (by decide) Fin.elim0

private lemma project_zero_one : exteriorPower.projection ℤ L 0 (1 : E) = scalarOne := by
  simpa only [ExteriorAlgebra.ιMulti_zero_apply] using
    exteriorPower.projection_ιMulti_self ℤ L 0 Fin.elim0

private lemma comul_one_zero_one (z : L) :
    component 0 1 1 (generator z) = scalarOne ⊗ₜ[ℤ] generator z := by
  rw [component, realizedComul_eq, generator_coe, ExteriorAlgebra.coproduct_ι]
  rw [TensorProduct.map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    project_zero_one, ← generator_coe z, project_generator, project_zero_generator,
    project_one_one, TensorProduct.zero_tmul, add_zero]

private lemma comul_one_one_zero (z : L) :
    component 1 0 1 (generator z) = generator z ⊗ₜ[ℤ] scalarOne := by
  rw [component, realizedComul_eq, generator_coe, ExteriorAlgebra.coproduct_ι]
  rw [TensorProduct.map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    project_one_one, ← generator_coe z, project_zero_generator, project_generator,
    project_zero_one, TensorProduct.zero_tmul, zero_add]

private lemma realized_wedge : realizedComul 2 wedge =
    (1 : E) ⊗ₜ[ℤ] (wedge : E) + (generator x : E) ⊗ₜ[ℤ] (generator y : E) -
      (generator y : E) ⊗ₜ[ℤ] (generator x : E) + (wedge : E) ⊗ₜ[ℤ] (1 : E) := by
  have hy : CliffordAlgebra.involute (ExteriorAlgebra.ι ℤ y) =
      -ExteriorAlgebra.ι ℤ y := by
    simpa only [generator_coe, pow_one, neg_one_smul] using
      ExteriorAlgebra.involute_of_mem_exteriorPower (A := ℤ) (M := L) (n := 1)
        (x := (generator y : E)) (generator y).property
  rw [realizedComul_eq, wedge_coe, ExteriorAlgebra.coproduct_ι_mul,
    ExteriorAlgebra.coproduct_ι, map_add, ExteriorAlgebra.signedInsertion_tmul,
    ExteriorAlgebra.signedInsertion_tmul]
  simp only [wedge_coe, generator_coe, mul_one, map_one, hy, TensorProduct.neg_tmul]
  abel

private lemma component_wedge : component 1 1 2 wedge =
    generator x ⊗ₜ[ℤ] generator y - generator y ⊗ₜ[ℤ] generator x := by
  have hw : exteriorPower.projection ℤ L 1 (wedge : E) = 0 :=
    exteriorPower.projection_eq_zero_of_mem ℤ L 1 2 (by decide) wedge wedge.property
  rw [component, realized_wedge]
  simp only [TensorProduct.map_add, TensorProduct.map_sub, TensorProduct.map_tmul,
    project_one_one, project_generator, hw, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, zero_add, add_zero]

private def entry (i j : Fin 2) : L →ₗ[ℤ] ℤ where
  toFun m := m i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def crossValue (i j k l : Fin 2) (t : (⋀[ℤ]^1 L) ⊗[ℤ] (⋀[ℤ]^1 L)) : ℤ :=
  TensorProduct.lid ℤ ℤ
    (TensorProduct.map ((entry i j).comp (exteriorPower.oneEquiv ℤ L).toLinearMap)
      ((entry k l).comp (exteriorPower.oneEquiv ℤ L).toLinearMap) t)

private lemma cross_xy : crossValue 0 0 0 1 (component 1 1 2 wedge) = 1 := by
  rw [component_wedge]
  simp only [crossValue, TensorProduct.map_sub, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, LinearMap.comp_apply, generator_value, map_sub]
  norm_num [entry, x, y]

private lemma cross_yx : crossValue 0 1 0 0 (component 1 1 2 wedge) = -1 := by
  rw [component_wedge]
  simp only [crossValue, TensorProduct.map_sub, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, LinearMap.comp_apply, generator_value, map_sub]
  norm_num [entry, x, y]

private abbrev unitCoordinate :=
  HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (ModuleCat.of ℤ (ULift.{0} ℤ))
private def unitPoint : (nativeUnitComplex.{0,0} ℤ).X 0 := unitCoordinate.inv.hom (ULift.up 1)
private def coaugmentedOne : ⋀[ℤ]^0 L := ((nativeComplexCoaug ℤ L).f 0).hom unitPoint

private lemma counit_one : unitCoordinate.hom.hom
    (((nativeComplexCounit ℤ L).f 0).hom coaugmentedOne) = (ULift.up (1 : ℤ)) := by
  have h := HomologicalComplex.congr_hom (nativeComplexCoaug_counit ℤ L) 0
  have hv := ConcreteCategory.congr_hom h unitPoint
  change ((nativeComplexCounit ℤ L).f 0).hom coaugmentedOne = unitPoint at hv
  exact (congrArg unitCoordinate.hom.hom hv).trans (ModuleCat.hom_inv_apply unitCoordinate _)

private lemma coaugmentedOne_coe : (coaugmentedOne : E) = 1 := by
  have h := nativeComplexCoaug_zero_value ℤ L unitPoint
  have hu : unitCoordinate.hom.hom unitPoint = (ULift.up (1 : ℤ)) :=
    ModuleCat.hom_inv_apply unitCoordinate _
  rw [hu] at h
  exact h.trans (one_smul ℤ (1 : E))

private lemma counit_positive : (nativeComplexCounit ℤ L).f 1 = 0 := by
  rw [nativeComplexCounit_f, ExteriorAlgebra.gradedCounit_ne ℤ L 1 (by decide), zero_comp]

private abbrev L' := ULift.{1} L
private def conjugation : L →ₗ⁅ℤ⁆ L :=
  (Matrix.reindexAlgEquiv ℤ ℤ (Equiv.swap (0 : Fin 2) 1)).toAlgHom.toLieHom
private def f : L →ₗ⁅ℤ⁆ L' :=
  (LieLift.downEquiv.{0,0,1} ℤ L).symm.toLieHom.comp conjugation
private def g : L' →ₗ⁅ℤ⁆ L := (LieLift.downEquiv.{0,0,1} ℤ L).toLieHom

private lemma f_x : f x = ULift.up x' := by
  apply ULift.ext
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private abbrev F := nativeLiftedComplexMapAtHeight.{0,0,1,1} ℤ L f
private abbrev G := nativeLiftedComplexMapAtHeight.{0,1,0,1} ℤ L' g

private lemma lifted_x_value :
    (exteriorPower.oneEquiv ℤ L' (((F.f 1).hom (ULift.up (generator x))).down)).down = x' := by
  rw [nativeLiftedComplexMapAtHeight_f_up]
  change (exteriorPower.oneEquiv ℤ L'
    (exteriorPower.map 1 f.toLinearMap (generator x))).down = x'
  have h : exteriorPower.map 1 f.toLinearMap (generator x) =
      (exteriorPower.oneEquiv ℤ L').symm (f x) := by
    change exteriorPower.map 1 f.toLinearMap (exteriorPower.ιMulti ℤ 1 (fun _ => x)) = _
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  rw [h, LinearEquiv.apply_symm_apply, f_x]
  rfl

example : ⁅x, y⁆ = y ∧ y ≠ 0 := ⟨bracket_xy, y_ne_zero⟩

example : exteriorPower.oneEquiv ℤ L ((C.d 2 1).hom wedge) = -y := by
  rw [chain_boundary, map_neg, generator_value]

example : (C.d 2 1).hom wedge ≠ 0 := by
  intro h
  have hv := congrArg (exteriorPower.oneEquiv ℤ L) h
  rw [chain_boundary, map_neg, generator_value, map_zero] at hv
  exact y_ne_zero (neg_eq_zero.mp hv)

example : wedge ≠ 0 := by
  intro h
  have hb : (C.d 2 1).hom wedge = 0 := by rw [h, map_zero]
  have hv := congrArg (exteriorPower.oneEquiv ℤ L) hb
  rw [chain_boundary, map_neg, generator_value, map_zero] at hv
  exact y_ne_zero (neg_eq_zero.mp hv)

example : component 0 1 1 (generator x) = scalarOne ⊗ₜ[ℤ] generator x :=
  comul_one_zero_one x

example : component 1 0 1 (generator x) = generator x ⊗ₜ[ℤ] scalarOne :=
  comul_one_one_zero x

example : component 1 1 2 wedge =
    generator x ⊗ₜ[ℤ] generator y - generator y ⊗ₜ[ℤ] generator x := component_wedge

example : crossValue 0 0 0 1 (component 1 1 2 wedge) = 1 := cross_xy

example : crossValue 0 1 0 0 (component 1 1 2 wedge) = -1 := cross_yx

example : crossValue 0 1 0 0 (component 1 1 2 wedge) ≠ 1 := by rw [cross_yx]; norm_num

example : (ExteriorAlgebra.gradedKoszulSwap ℤ L 2).hom
    ((ExteriorAlgebra.tensorDegreeι ℤ L 1 1 2 rfl).hom (generator x ⊗ₜ[ℤ] generator y)) =
    -((ExteriorAlgebra.tensorDegreeι ℤ L 1 1 2 rfl).hom (generator y ⊗ₜ[ℤ] generator x)) := by
  have h := ExteriorAlgebra.tensorDegreeι_koszulSwap ℤ L 1 1 2 rfl
  simp only [Nat.mul_one, pow_one, neg_one_zsmul] at h
  have hv := ConcreteCategory.congr_hom h (generator x ⊗ₜ[ℤ] generator y)
  change (ExteriorAlgebra.gradedKoszulSwap ℤ L 2).hom
    ((ExteriorAlgebra.tensorDegreeι ℤ L 1 1 2 rfl).hom (generator x ⊗ₜ[ℤ] generator y)) =
    -((ExteriorAlgebra.tensorDegreeι ℤ L 1 1 2 rfl).hom
      (TensorProduct.comm ℤ (⋀[ℤ]^1 L) (⋀[ℤ]^1 L) (generator x ⊗ₜ[ℤ] generator y))) at hv
  rw [TensorProduct.comm_tmul] at hv
  exact hv

example : nativeComplexComul ℤ L ≫ (HomologicalComplex.koszulTensorBraidingIso C C).hom =
    nativeComplexComul ℤ L := nativeComplexComul_cocommutative ℤ L

example : (coaugmentedOne : E) = 1 := coaugmentedOne_coe

example : unitCoordinate.hom.hom (((nativeComplexCounit ℤ L).f 0).hom coaugmentedOne) =
    (ULift.up (1 : ℤ)) := counit_one

example : ((nativeComplexCounit ℤ L).f 1).hom (generator x) = 0 := by
  rw [counit_positive]
  rfl

example : primitiveDegreeOneEquiv ℤ L (primitiveGenerator ℤ L y) = y :=
  (primitiveDegreeOneEquiv ℤ L).apply_symm_apply y

example : (primitiveDegreeOneEquiv ℤ L).symm
    (primitiveDegreeOneEquiv ℤ L (primitiveGenerator ℤ L y)) = primitiveGenerator ℤ L y :=
  (primitiveDegreeOneEquiv ℤ L).symm_apply_apply _

example : ((primitiveComplexInclusion ℤ L).f 1).hom (primitiveGenerator ℤ L y) = generator y :=
  rfl

example : ((primitiveComplex ℤ L).d 1 0).hom (primitiveGenerator ℤ L y) = 0 := by
  simp only [primitiveComplex, ChainComplex.of_d, primitiveDifferential_zero,
    ModuleCat.hom_ofHom, LinearMap.zero_apply]

example : primitiveGenerator ℤ L y ≠ 0 := by
  intro h
  have hv := (primitiveDegreeOneEquiv ℤ L).apply_symm_apply y
  change primitiveDegreeOneEquiv ℤ L (primitiveGenerator ℤ L y) = y at hv
  rw [h, map_zero] at hv
  exact y_ne_zero hv.symm

example : (exteriorPower.oneEquiv ℤ L' (((F.f 1).hom (ULift.up (generator x))).down)).down =
    x' := lifted_x_value

example : (exteriorPower.oneEquiv ℤ L' (((F.f 1).hom (ULift.up (generator x))).down)).down ≠
    x := by rw [lifted_x_value]; exact x'_ne_x

example : F ≫ G = nativeLiftedComplexMapAtHeight.{0,0,0,1} ℤ L (g.comp f) :=
  nativeLiftedComplexMapAtHeight_comp ℤ L f g

example : nativeComplexMap ℤ L conjugation ≫ nativeComplexCounit ℤ L =
    nativeComplexCounit ℤ L := nativeComplexMap_counit ℤ L conjugation

example : nativeComplexCoaug ℤ L ≫ nativeComplexMap ℤ L conjugation =
    nativeComplexCoaug ℤ L := nativeComplexMap_coaug ℤ L conjugation

example : IsComonHom (nativeComplexMap ℤ L conjugation) :=
  nativeComplexMapIsComonHom ℤ L conjugation

example : nativeComplexMap ℤ L conjugation ≫ nativeComplexComul ℤ L =
    nativeComplexComul ℤ L ≫ HomologicalComplex.tensorHom
      (nativeComplexMap ℤ L conjugation) (nativeComplexMap ℤ L conjugation) :=
  nativeComplexMap_comul ℤ L conjugation

end IntegralCECoalgebraTransportTests
