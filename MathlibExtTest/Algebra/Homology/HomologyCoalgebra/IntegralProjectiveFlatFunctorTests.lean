/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.ProjectiveFlatFunctor
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoalgebraNaturality
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Algebra.Lie.OfAssociative
public meta import Mathlib.Tactic.NormNum

/-!
# An integral client of the earned projective-flat coalgebra functor

The two-generator integral abelian Lie algebra has free exterior chain
terms and flat actual homology. These coefficient facts earn both native
Künneth comparisons through the general theorem. The constructed coalgebra
functor sends the nonzero degree-one class of the first generator to the
distinct class of the second generator under interchange.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ChevalleyEilenberg
open scoped ModuleCat.UniverseTensor TensorProduct

namespace IntegralProjectiveFlatFunctorTests

private abbrev L := ℤ × ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
private abbrev MC := ModuleCat.{0} ℤ
private abbrev C := (canonicalChainData ℤ L).complex
private abbrev E := ExteriorAlgebra ℤ L

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{0, 0} (R := ℤ)
local instance : ComonObj C := nativeComonObj ℤ L

private lemma bracket_zero (x y : L) : ⁅x, y⁆ = 0 := by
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
  | succ n =>
      simp only [bracketBoundary, bracket_zero, zero_first_wedge, smul_zero,
        Finset.sum_const_zero, LinearMap.zero_apply]

private lemma zeroDifferential : HomologicalComplex.ZeroDifferential C := by
  intro i j
  by_cases h : i = j + 1
  · subst i
    rw [ChainData.complex_d_succ]
    apply ModuleCat.hom_ext
    exact differential_zero j
  · exact C.shape i j h

private theorem terms_projective (n : ℕ) : Projective (C.X n) := by
  change Projective (ModuleCat.of ℤ (⋀[ℤ]^n L))
  letI : Module.Free ℤ (⋀[ℤ]^n L) := inferInstance
  infer_instance

private theorem homology_flat (n : ℕ) : Module.Flat ℤ (C.homology n) := by
  letI : Projective (C.X n) := terms_projective n
  letI : Module.Flat ℤ (C.X n) := inferInstance
  exact Module.Flat.of_linearEquiv
    (C.zeroDifferentialHomologyIso n zeroDifferential).toLinearEquiv.symm

private def earned : HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.Data ℤ C :=
  HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.ofProjectiveTermsFlatHomology
    ℤ C terms_projective homology_flat

private def source : HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.Eligible ℤ :=
  ⟨nativeCoalgebra ℤ L, terms_projective, homology_flat⟩

private def swap : L →ₗ⁅ℤ⁆ L where
  toLinearMap := (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
  map_lie' x y := by rw [bracket_zero, bracket_zero, map_zero]

private abbrev f : C ⟶ C := nativeComplexMap ℤ L swap
local instance : IsComonHom f := nativeComplexMapIsComonHom ℤ L swap

private def sourceSwap : source ⟶ source := ObjectProperty.homMk (Comon.Hom.mk f)
private abbrev F := HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.homologyCoalgebraFunctor ℤ

private def x : L := (1, 0)
private def y : L := (0, 1)
private def generator (z : L) : ⋀[ℤ]^1 L := (exteriorPower.oneEquiv ℤ L).symm z
private def class (n : ℕ) (a : ⋀[ℤ]^n L) : C.homology n :=
  (C.zeroDifferentialHomologyIso n zeroDifferential).inv.hom a

private lemma class_read (n : ℕ) (a : ⋀[ℤ]^n L) :
    (C.zeroDifferentialHomologyIso n zeroDifferential).hom.hom (class n a) = a :=
  ModuleCat.hom_inv_apply (C.zeroDifferentialHomologyIso n zeroDifferential) a

private lemma generator_coe (z : L) : (generator z : E) = ExteriorAlgebra.ι ℤ z := by
  change ExteriorAlgebra.ιMulti ℤ 1 (fun _ => z) = ExteriorAlgebra.ι ℤ z
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]

private lemma swap_generator (z : L) :
    exteriorPower.map 1 swap.toLinearMap (generator z) = generator (swap z) := by
  apply Subtype.ext
  rw [exteriorPower.coe_map, generator_coe, ExteriorAlgebra.map_apply_ι]
  exact (generator_coe (swap z)).symm

private lemma f_generator : (f.f 1).hom (generator x) = generator y := by
  change exteriorPower.map 1 swap.toLinearMap (generator x) = generator y
  rw [swap_generator]
  rfl

private lemma map_class_x : ((F.map sourceSwap).hom 1).hom (class 1 (generator x)) =
    class 1 (generator y) := by
  change HomologicalComplex.homologyMap f 1 (class 1 (generator x)) = class 1 (generator y)
  apply (ModuleCat.mono_iff_injective
    (C.zeroDifferentialHomologyIso 1 zeroDifferential).hom).mp inferInstance
  have h := congrArg (fun g => g.hom (class 1 (generator x)))
    (HomologicalComplex.zeroDifferentialHomologyIso_naturality f 1 zeroDifferential zeroDifferential)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, class_read, f_generator] using h

example : IsIso (HomologicalComplex.GradedHomology.tensorator C C) := earned.comparison.square

example : IsIso (HomologicalComplex.GradedHomology.tensorator C (C ⊗ C)) :=
  earned.comparison.triple

example : class 1 (generator x) ≠ 0 := by
  intro h
  have hg := congrArg (fun a => (C.zeroDifferentialHomologyIso 1 zeroDifferential).hom.hom a) h
  rw [class_read, map_zero] at hg
  have hx := congrArg (exteriorPower.oneEquiv ℤ L) hg
  simp only [generator, LinearEquiv.apply_symm_apply, map_zero] at hx
  have h1 := congrArg Prod.fst hx
  norm_num [x] at h1

example : ((F.map sourceSwap).hom 1).hom (class 1 (generator x)) = class 1 (generator y) :=
  map_class_x

example : ((F.map sourceSwap).hom 1).hom (class 1 (generator x)) ≠ class 1 (generator x) := by
  rw [map_class_x]
  intro h
  have hg := congrArg (fun a => (C.zeroDifferentialHomologyIso 1 zeroDifferential).hom.hom a) h
  rw [class_read, class_read] at hg
  have hxy := congrArg (exteriorPower.oneEquiv ℤ L) hg
  simp only [generator, LinearEquiv.apply_symm_apply] at hxy
  have h1 := congrArg Prod.fst hxy
  norm_num [x, y] at h1

example : (F.map sourceSwap).hom ≫ ComonObj.counit (X := (F.obj source).X) =
    ComonObj.counit (X := (F.obj source).X) :=
  HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.homologyCoalgebraFunctor_map_counit
    ℤ sourceSwap

example : (F.map sourceSwap).hom ≫ ComonObj.comul (X := (F.obj source).X) =
    ComonObj.comul (X := (F.obj source).X) ≫ ((F.map sourceSwap).hom ⊗ₘ (F.map sourceSwap).hom) :=
  HomologicalComplex.HomologyCoalgebra.ProjectiveFlat.homologyCoalgebraFunctor_map_comul
    ℤ sourceSwap

end IntegralProjectiveFlatFunctorTests
