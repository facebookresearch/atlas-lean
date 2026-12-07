/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyCoalgebra
public import MathlibExt.Algebra.Homology.GradedHomology.ZeroDifferential
public import Mathlib.Algebra.Lie.OfAssociative
public meta import Mathlib.Tactic.NormNum

/-!
# Integral CE homology and its actual Künneth coalgebra

The integral two-generator abelian Lie algebra has a nonzero exterior
degree-two class. Its CE differential is zero, which earns the
canonical Künneth tensorator isomorphisms. The constructed homology
coalgebra has cross coefficients `1` and `−1`. Interchanging the two
generators sends the degree-two homology class to its negative.

All homology carriers and comparison maps are native. The client
constructs the local comparison data from zero differential equations
and uses the actual source CE comonoid; no output coalgebra is input.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ChevalleyEilenberg
open scoped TensorProduct ModuleCat.UniverseTensor

namespace IntegralCEKunnethTests

private abbrev L := ℤ × ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
private abbrev MC := ModuleCat.{0} ℤ
private abbrev C := (canonicalChainData ℤ L).complex
private abbrev E := ExteriorAlgebra ℤ L
private abbrev H := HomologicalComplex.GradedHomology.homologyFunctor (V := MC)

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{0, 0} (R := ℤ)
local instance : ComonObj C := nativeComonObj ℤ L

private def x : L := (1, 0)
private def y : L := (0, 1)
private def generator (z : L) : ⋀[ℤ]^1 L := (exteriorPower.oneEquiv ℤ L).symm z
private def wedge : ⋀[ℤ]^2 L := exteriorPower.ιMulti ℤ 2 (Matrix.vecCons x (fun _ => y))

private lemma bracket_zero (a b : L) : ⁅a, b⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

private lemma zero_first_wedge (n : ℕ) (v : Fin n → L) :
    exteriorPower.ιMulti ℤ (n + 1) (Matrix.vecCons (0 : L) v) = 0 :=
  (exteriorPower.ιMulti ℤ (n + 1)).toMultilinearMap.map_coord_zero 0 rfl

private lemma differential_zero (n : ℕ) : differential ℤ L n = 0 := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  rw [differential_apply_ιMulti]
  cases n with
  | zero => rfl
  | succ n => simp only [bracketBoundary, bracket_zero, zero_first_wedge, smul_zero,
      Finset.sum_const_zero, LinearMap.zero_apply]

private lemma zeroDifferential : HomologicalComplex.ZeroDifferential C := by
  intro i j
  by_cases h : i = j + 1
  · subst i
    rw [ChainData.complex_d_succ]
    apply ModuleCat.hom_ext
    exact differential_zero j
  · exact C.shape i j h

private def data : ChevalleyEilenberg.HomologyTransport.Data ℤ L where
  square := HomologicalComplex.ZeroDifferential.isIso_tensorator zeroDifferential zeroDifferential
  triple := HomologicalComplex.ZeroDifferential.isIso_tensorator zeroDifferential
    (HomologicalComplex.ZeroDifferential.tensor zeroDifferential zeroDifferential)

private abbrev A := ChevalleyEilenberg.HomologyTransport.coalgebra ℤ L data
private abbrev ΔH := ChevalleyEilenberg.HomologyTransport.comul ℤ L data
private abbrev εH := ChevalleyEilenberg.HomologyTransport.counit ℤ L data
private abbrev degreeIso := HomologicalComplex.ZeroDifferential.gradedIso zeroDifferential
private def class (n : ℕ) (a : ⋀[ℤ]^n L) : C.homology n := (degreeIso.inv n).hom a

private lemma degree_class (n : ℕ) (a : ⋀[ℤ]^n L) :
    (degreeIso.hom n).hom (class n a) = a := ModuleCat.hom_inv_apply (degreeIso.app n) a

private lemma generator_coe (z : L) : (generator z : E) = ExteriorAlgebra.ι ℤ z := by
  change ExteriorAlgebra.ιMulti ℤ 1 (fun _ => z) = ExteriorAlgebra.ι ℤ z
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

private lemma wedge_coe : (wedge : E) = ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y := by
  change ExteriorAlgebra.ιMulti ℤ 2 (Matrix.vecCons x (fun _ => y)) = _
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  change ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ιMulti ℤ 1 (fun _ => y) = _
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

private def first : L →ₗ[ℤ] ℤ where
  toFun z := z.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private def second : L →ₗ[ℤ] ℤ where
  toFun z := z.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private def coordinate (f : L →ₗ[ℤ] ℤ) : E →ₗ[ℤ] ℤ :=
  f.comp ((exteriorPower.oneEquiv ℤ L).toLinearMap.comp (exteriorPower.projection ℤ L 1))
private def tensorCoordinate (f g : L →ₗ[ℤ] ℤ) : E ⊗[ℤ] E →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp (TensorProduct.map (coordinate f) (coordinate g))

private lemma coordinate_generator (f : L →ₗ[ℤ] ℤ) (z : L) :
    coordinate f (generator z : E) = f z := by
  simp only [coordinate, LinearMap.comp_apply, exteriorPower.projection_subtype_apply,
    LinearEquiv.apply_symm_apply, generator]

private lemma coordinate_one (f : L →ₗ[ℤ] ℤ) : coordinate f (1 : E) = 0 := by
  have h : exteriorPower.projection ℤ L 1 (1 : E) = 0 := by
    simpa only [ExteriorAlgebra.ιMulti_zero_apply] using
      exteriorPower.projection_ιMulti_ne ℤ L 1 0 (by decide) Fin.elim0
  simp only [coordinate, LinearMap.comp_apply, h, map_zero]

private lemma coordinate_wedge (f : L →ₗ[ℤ] ℤ) : coordinate f (wedge : E) = 0 := by
  have h : exteriorPower.projection ℤ L 1 (wedge : E) = 0 :=
    exteriorPower.projection_eq_zero_of_mem ℤ L 1 2 (by decide) wedge wedge.property
  simp only [coordinate, LinearMap.comp_apply, h, map_zero]

private lemma coproduct_wedge : ExteriorAlgebra.coproduct ℤ L (wedge : E) =
    (1 : E) ⊗ₜ[ℤ] (wedge : E) + (generator x : E) ⊗ₜ[ℤ] (generator y : E) -
      (generator y : E) ⊗ₜ[ℤ] (generator x : E) + (wedge : E) ⊗ₜ[ℤ] (1 : E) := by
  rw [wedge_coe, ExteriorAlgebra.coproduct_ι_mul, ExteriorAlgebra.coproduct_ι,
    map_add, ExteriorAlgebra.signedInsertion_tmul, ExteriorAlgebra.signedInsertion_tmul]
  simp only [wedge_coe, generator_coe, mul_one, map_one, CliffordAlgebra.involute_ι,
    TensorProduct.neg_tmul]
  abel

private lemma cross_xy : tensorCoordinate first second
    (ExteriorAlgebra.coproduct ℤ L (wedge : E)) = 1 := by
  rw [coproduct_wedge]
  simp only [tensorCoordinate, LinearMap.comp_apply, map_add, map_sub,
    TensorProduct.map_add, TensorProduct.map_sub, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, coordinate_one, coordinate_wedge, coordinate_generator]
  norm_num [first, second, x, y]

private lemma cross_yx : tensorCoordinate second first
    (ExteriorAlgebra.coproduct ℤ L (wedge : E)) = -1 := by
  rw [coproduct_wedge]
  simp only [tensorCoordinate, LinearMap.comp_apply, map_add, map_sub,
    TensorProduct.map_add, TensorProduct.map_sub, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, coordinate_one, coordinate_wedge, coordinate_generator]
  norm_num [first, second, x, y]

private def realizedHomologyComul (n : ℕ) (a : ⋀[ℤ]^n L) : E ⊗[ℤ] E :=
  (ExteriorAlgebra.tensorDegreeRealize ℤ L n).hom
    (((HomologicalComplex.ZeroDifferential.gradedIso
      (HomologicalComplex.ZeroDifferential.tensor zeroDifferential zeroDifferential)).hom n).hom
      (((ΔH ≫ HomologicalComplex.GradedHomology.tensorator C C) n).hom (class n a)))

private lemma realizedHomologyComul_eq (n : ℕ) (a : ⋀[ℤ]^n L) :
    realizedHomologyComul n a = ExteriorAlgebra.coproduct ℤ L (a : E) := by
  have hn := HomologicalComplex.ZeroDifferential.homologyIso_naturality
    zeroDifferential
    (HomologicalComplex.ZeroDifferential.tensor zeroDifferential zeroDifferential)
    (nativeComplexComul ℤ L) n
  have hv := ConcreteCategory.congr_hom hn (class n a)
  rw [realizedHomologyComul, ChevalleyEilenberg.HomologyTransport.comul_tensorator]
  change (ExteriorAlgebra.tensorDegreeRealize ℤ L n).hom
    (((HomologicalComplex.ZeroDifferential.gradedIso
      (HomologicalComplex.ZeroDifferential.tensor zeroDifferential zeroDifferential)).hom n).hom
      (HomologicalComplex.homologyMap (nativeComplexComul ℤ L) n (class n a))) = _
  rw [hv, degree_class]
  have hc := ConcreteCategory.congr_hom (ExteriorAlgebra.gradedCoproduct_realize ℤ L n) a
  simpa only [nativeComplexComul_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, Submodule.subtype_apply] using hc

private def swap : L →ₗ⁅ℤ⁆ L where
  toLinearMap := (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
  map_lie' a b := by rw [bracket_zero, bracket_zero, map_zero]

private lemma swap_wedge : exteriorPower.map 2 swap.toLinearMap wedge = -wedge := by
  apply Subtype.ext
  rw [exteriorPower.coe_map, wedge_coe, map_mul,
    ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
  change ExteriorAlgebra.ι ℤ y * ExteriorAlgebra.ι ℤ x = -(wedge : E)
  rw [wedge_coe]
  exact ExteriorAlgebra.ι_mul_ι_comm _ _

example : HomologicalComplex.ZeroDifferential C := zeroDifferential

example : (HomologicalComplex.GradedHomology.tensorator C C) ≫
    inv (HomologicalComplex.GradedHomology.tensorator C C) = 𝟙 _ := by
  letI := data.square
  exact IsIso.hom_inv_id _

example : ΔH ≫ HomologicalComplex.GradedHomology.tensorator C C = H.map (nativeComplexComul ℤ L) :=
  ChevalleyEilenberg.HomologyTransport.comul_tensorator ℤ L data

example : ΔH ≫ (εH ⊗ₘ 𝟙 A.X) = (λ_ A.X).inv :=
  ChevalleyEilenberg.HomologyTransport.counit_comul ℤ L data

example : ΔH ≫ (𝟙 A.X ⊗ₘ εH) = (ρ_ A.X).inv :=
  ChevalleyEilenberg.HomologyTransport.comul_counit ℤ L data

example : ΔH ≫ (ΔH ⊗ₘ 𝟙 A.X) ≫ (α_ A.X A.X A.X).hom = ΔH ≫ (𝟙 A.X ⊗ₘ ΔH) :=
  ChevalleyEilenberg.HomologyTransport.comul_assoc ℤ L data

example : (degreeIso.hom 2).hom (class 2 wedge) = wedge := degree_class 2 wedge

example : tensorCoordinate first second (realizedHomologyComul 2 wedge) = 1 := by
  rw [realizedHomologyComul_eq]
  exact cross_xy

example : tensorCoordinate second first (realizedHomologyComul 2 wedge) = -1 := by
  rw [realizedHomologyComul_eq]
  exact cross_yx

example : (class 2 wedge) ≠ 0 := by
  intro h
  have hv : (wedge : E) = 0 := by
    have hd := congrArg (fun z => (degreeIso.hom 2).hom z) h
    rw [degree_class, map_zero] at hd
    exact congrArg Subtype.val hd
  have hc := cross_xy
  rw [hv, map_zero, map_zero] at hc
  exact (by decide : (0 : ℤ) ≠ 1) hc

example : ChevalleyEilenberg.HomologyTransport.map ℤ data data LieHom.id = 𝟙 A :=
  ChevalleyEilenberg.HomologyTransport.map_id ℤ data

example : ChevalleyEilenberg.HomologyTransport.map ℤ data data swap ≫
    ChevalleyEilenberg.HomologyTransport.map ℤ data data swap =
      ChevalleyEilenberg.HomologyTransport.map ℤ data data (swap.comp swap) :=
  ChevalleyEilenberg.HomologyTransport.map_comp ℤ data data data swap swap

end IntegralCEKunnethTests
