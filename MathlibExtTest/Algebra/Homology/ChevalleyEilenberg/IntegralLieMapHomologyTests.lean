/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.AbelianProjectiveFlat
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyDegreeOneDesc
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyPrimitives
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyZeroDifferentialCoordinates
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Tactic

/-!
# Integral Lie-map clients of earned CE homology coalgebras

The free integral abelian Lie algebra on two generators supplies
projective CE terms and flat native homology. Its actual Lie map with
weights two and three acts on the two degree-one classes by those
weights and on their nonzero exterior degree-two class by six. The
actual constructed coproduct has cross coordinates one and minus one,
and after the Lie map these become six and minus six.

All coefficients, classes, maps and comparisons are constructed from
the canonical CE complex and the earned projective-flat factory.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ChevalleyEilenberg
open scoped TensorProduct ModuleCat.UniverseTensor
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

namespace IntegralLieMapHomologyTests

private abbrev L := ℤ × ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
private abbrev MC := ModuleCat.{0} ℤ
private abbrev C := (canonicalChainData ℤ L).complex
private abbrev E := ExteriorAlgebra ℤ L

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{0, 0} (R := ℤ)

private theorem bracket_zero (a b : L) : ⁅a, b⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

local instance : IsLieAbelian L := ⟨bracket_zero⟩

private abbrev source := AbelianProjectiveFlat.eligible ℤ L
private abbrev F := HomologyProjectiveFlat.functor ℤ
private abbrev A := F.obj source
private abbrev hC := AbelianProjectiveFlat.complex_zeroDifferential ℤ L
private abbrev degreeIso := HomologyProjectiveFlat.degreeComparison ℤ source hC

private def x : L := (1, 0)
private def y : L := (0, 1)
private abbrev generator (z : L) := HomologyOne.generator ℤ L z
private def wedge : ⋀[ℤ]^2 L := exteriorPower.ιMulti ℤ 2 (Matrix.vecCons x (fun _ => y))

private def class (n : ℕ) (a : ⋀[ℤ]^n L) : A.X n := (degreeIso.inv n).hom a

private theorem class_read (n : ℕ) (a : ⋀[ℤ]^n L) :
    (degreeIso.hom n).hom (class n a) = a :=
  ModuleCat.hom_inv_apply (degreeIso.app n) a

private def dilate : L →ₗ⁅ℤ⁆ L where
  toLinearMap := ((2 : ℤ) • LinearMap.fst ℤ ℤ ℤ).prod
    ((3 : ℤ) • LinearMap.snd ℤ ℤ ℤ)
  map_lie' a b := by rw [bracket_zero, bracket_zero, map_zero]

private def modelDilate : source ⟶ source :=
  ObjectProperty.homMk (canonicalMap ℤ L dilate)

private theorem dilate_x : dilate x = (2 : ℤ) • x := by
  ext <;> norm_num [dilate, x]

private theorem dilate_y : dilate y = (3 : ℤ) • y := by
  ext <;> norm_num [dilate, y]

private theorem wedge_coe : (wedge : E) = ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y := by
  change ExteriorAlgebra.ιMulti ℤ 2 (Matrix.vecCons x (fun _ => y)) = _
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  change ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ιMulti ℤ 1 (fun _ => y) = _
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

private theorem dilate_wedge : exteriorPower.map 2 dilate.toLinearMap wedge = (6 : ℤ) • wedge := by
  apply Subtype.ext
  rw [exteriorPower.coe_map, wedge_coe, map_mul,
    ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, dilate_x, dilate_y]
  simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  norm_num [wedge_coe]

private theorem map_class_wedge : (F.map modelDilate).hom 2 (class 2 wedge) =
    (6 : ℤ) • class 2 wedge := by
  apply (degreeIso.app 2).toLinearEquiv.injective
  have h := congrArg (fun g => g 2)
    (HomologyProjectiveFlat.degreeComparison_naturality ℤ modelDilate hC hC)
  have hv := congrArg (fun g => g (class 2 wedge)) h
  change (degreeIso.hom 2).hom ((F.map modelDilate).hom 2 (class 2 wedge)) =
    (nativeComplexMap ℤ L dilate).f 2 ((degreeIso.hom 2).hom (class 2 wedge)) at hv
  rw [class_read, nativeComplexMap_f, dilate_wedge] at hv
  simpa only [map_smul, class_read] using hv

private def first : L →ₗ[ℤ] ℤ := LinearMap.fst ℤ ℤ ℤ
private def second : L →ₗ[ℤ] ℤ := LinearMap.snd ℤ ℤ ℤ
private def coordinate (f : L →ₗ[ℤ] ℤ) : E →ₗ[ℤ] ℤ :=
  f.comp ((exteriorPower.oneEquiv ℤ L).toLinearMap.comp (exteriorPower.projection ℤ L 1))
private def tensorCoordinate (f g : L →ₗ[ℤ] ℤ) : E ⊗[ℤ] E →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp (TensorProduct.map (coordinate f) (coordinate g))

private theorem coordinate_generator (f : L →ₗ[ℤ] ℤ) (z : L) :
    coordinate f (generator z : E) = f z := by
  simp only [coordinate, LinearMap.comp_apply, exteriorPower.projection_subtype_apply,
    HomologyOne.generator, LinearEquiv.apply_symm_apply]

private theorem coordinate_one (f : L →ₗ[ℤ] ℤ) : coordinate f (1 : E) = 0 := by
  have h : exteriorPower.projection ℤ L 1 (1 : E) = 0 := by
    simpa only [ExteriorAlgebra.ιMulti_zero_apply] using
      exteriorPower.projection_ιMulti_ne ℤ L 1 0 (by decide) Fin.elim0
  simp only [coordinate, LinearMap.comp_apply, h, map_zero]

private theorem coordinate_wedge (f : L →ₗ[ℤ] ℤ) : coordinate f (wedge : E) = 0 := by
  have h : exteriorPower.projection ℤ L 1 (wedge : E) = 0 :=
    exteriorPower.projection_eq_zero_of_mem ℤ L 1 2 (by decide) wedge wedge.property
  simp only [coordinate, LinearMap.comp_apply, h, map_zero]

private theorem coproduct_wedge : ExteriorAlgebra.coproduct ℤ L (wedge : E) =
    (1 : E) ⊗ₜ[ℤ] (wedge : E) + (generator x : E) ⊗ₜ[ℤ] (generator y : E) -
      (generator y : E) ⊗ₜ[ℤ] (generator x : E) + (wedge : E) ⊗ₜ[ℤ] (1 : E) := by
  rw [wedge_coe, ExteriorAlgebra.coproduct_ι_mul, ExteriorAlgebra.coproduct_ι,
    map_add, ExteriorAlgebra.signedInsertion_tmul, ExteriorAlgebra.signedInsertion_tmul]
  simp only [wedge_coe, HomologyOne.generator_coe, mul_one, map_one,
    CliffordAlgebra.involute_ι, TensorProduct.neg_tmul]
  abel

private theorem cross_xy : tensorCoordinate first second
    (ExteriorAlgebra.coproduct ℤ L (wedge : E)) = 1 := by
  rw [coproduct_wedge]
  simp only [tensorCoordinate, LinearMap.comp_apply, map_add, map_sub,
    TensorProduct.map_add, TensorProduct.map_sub, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, coordinate_one, coordinate_wedge, coordinate_generator]
  norm_num [first, second, x, y]

private theorem cross_yx : tensorCoordinate second first
    (ExteriorAlgebra.coproduct ℤ L (wedge : E)) = -1 := by
  rw [coproduct_wedge]
  simp only [tensorCoordinate, LinearMap.comp_apply, map_add, map_sub,
    TensorProduct.map_add, TensorProduct.map_sub, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, coordinate_one, coordinate_wedge, coordinate_generator]
  norm_num [first, second, x, y]

private def realizedComul (n : ℕ) (z : A.X n) : E ⊗[ℤ] E :=
  (ExteriorAlgebra.tensorDegreeRealize ℤ L n).hom
    (((degreeIso.hom ⊗ₘ degreeIso.hom) n).hom (ComonObj.comul (X := A.X) n z))

private theorem realizedComul_class (n : ℕ) (a : ⋀[ℤ]^n L) :
    realizedComul n (class n a) = ExteriorAlgebra.coproduct ℤ L (a : E) := by
  have h := congrArg (fun g => g n)
    (HomologyProjectiveFlat.comul_degreeComparison ℤ source hC)
  have hv := congrArg (fun g => g (class n a)) h
  change (((degreeIso.hom ⊗ₘ degreeIso.hom) n).hom
      (ComonObj.comul (X := A.X) n (class n a))) =
    (nativeComplexComul ℤ L).f n ((degreeIso.hom n).hom (class n a)) at hv
  rw [realizedComul, hv, class_read]
  have hc := ConcreteCategory.congr_hom (ExteriorAlgebra.gradedCoproduct_realize ℤ L n) a
  simpa only [nativeComplexComul_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, Submodule.subtype_apply] using hc

private theorem realizedComul_smul (n : ℕ) (r : ℤ) (z : A.X n) :
    realizedComul n (r • z) = r • realizedComul n z := by
  simp only [realizedComul, map_smul]

private theorem class_wedge_ne_zero : class 2 wedge ≠ 0 := by
  intro h
  have ha : (wedge : E) = 0 := by
    have hd := congrArg (fun z => (degreeIso.hom 2).hom z) h
    rw [class_read, map_zero] at hd
    exact congrArg Subtype.val hd
  have hc := cross_xy
  rw [ha, map_zero, map_zero] at hc
  norm_num at hc

example : Projective (C.X 1) := AbelianProjectiveFlat.terms_projective ℤ L 1

example : Module.Flat ℤ (C.homology 2) := AbelianProjectiveFlat.homology_flat ℤ L 2

example : IsIso (HomologicalComplex.GradedHomology.tensorator C C) :=
  (HomologyProjectiveFlat.comparisonData ℤ source).square

example : HomologyOne.classOf ℤ L x ≠ 0 := by
  intro h
  have hx := congrArg (HomologyOne.desc ℤ L (ModuleCat.of ℤ ℤ) first
    (fun a b => by rw [bracket_zero, map_zero])) h
  rw [HomologyOne.desc_classOf, map_zero] at hx
  norm_num [first, x] at hx

example : (F.map modelDilate).hom 1 (HomologyOne.classOf ℤ L x) =
    (2 : ℤ) • HomologyOne.classOf ℤ L x := by
  change HomologicalComplex.homologyMap (nativeComplexMap ℤ L dilate) 1
    (HomologyOne.classOf ℤ L x) = _
  rw [HomologyOne.classOf_naturality, dilate_x]
  exact (HomologyOne.classMap ℤ L).map_smul 2 x

example : (F.map modelDilate).hom 1 (HomologyOne.classOf ℤ L y) =
    (3 : ℤ) • HomologyOne.classOf ℤ L y := by
  change HomologicalComplex.homologyMap (nativeComplexMap ℤ L dilate) 1
    (HomologyOne.classOf ℤ L y) = _
  rw [HomologyOne.classOf_naturality, dilate_y]
  exact (HomologyOne.classMap ℤ L).map_smul 3 y

example : (F.map modelDilate).hom 2 (class 2 wedge) = (6 : ℤ) • class 2 wedge := map_class_wedge

example : class 2 wedge ≠ 0 := class_wedge_ne_zero

example : tensorCoordinate first second (realizedComul 2 (class 2 wedge)) = 1 := by
  rw [realizedComul_class]
  exact cross_xy

example : tensorCoordinate second first (realizedComul 2 (class 2 wedge)) = -1 := by
  rw [realizedComul_class]
  exact cross_yx

example : tensorCoordinate first second
    (realizedComul 2 ((F.map modelDilate).hom 2 (class 2 wedge))) = 6 := by
  rw [map_class_wedge, realizedComul_smul, map_smul, realizedComul_class, cross_xy]
  norm_num

example : tensorCoordinate second first
    (realizedComul 2 ((F.map modelDilate).hom 2 (class 2 wedge))) = -6 := by
  rw [map_class_wedge, realizedComul_smul, map_smul, realizedComul_class, cross_yx]
  norm_num

example : (F.map modelDilate).hom 2 ≫ HomologyProjectiveFlat.comulComponent ℤ source 1 1 =
    HomologyProjectiveFlat.comulComponent ℤ source 1 1 ≫
      ((F.map modelDilate).hom 1 ⊗ₘ (F.map modelDilate).hom 1) :=
  HomologyProjectiveFlat.comulComponent_naturality ℤ modelDilate 1 1

example : HomologyProjectiveFlat.coaugmentation ℤ source ≫ (F.map modelDilate).hom =
    HomologyProjectiveFlat.coaugmentation ℤ source :=
  HomologyProjectiveFlat.coaugmentation_naturality ℤ modelDilate

end IntegralLieMapHomologyTests
