/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyBialgebra.ZeroDifferentialOperations
public import MathlibExt.Algebra.Homology.ChainComplex.DegreeZeroMonoidal
public import MathlibExt.Algebra.Category.ModuleCat.FreeBraided
public import MathlibExt.CategoryTheory.Monoidal.Types.Hopf
public import MathlibExt.CategoryTheory.Monoidal.LocalHopfFunctor
public import Mathlib.Tactic

/-!
# An integral cyclic-group client of earned homology Hopf transport

The free integral module on the infinite cyclic group is received in
chain degree zero through the canonical lifted-scalar and degree-zero
functors. Its projective terms and flat native homology are proved.
The earned homology Hopf functor then sends the group generator to a
nonzero class, its antipode to the distinct inverse class, and its
square to the nonzero doubled class. Its actual coproduct is grouplike
and nonzero. No comparison certificate or output Hopf law is supplied.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal
open HomologicalComplex
open scoped TensorProduct ModuleCat.UniverseTensor
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

namespace HomologicalComplex.HomologyBialgebra.IntegralCyclicGroupTests

local notation "MC" => ModuleCat.{0} ℤ
local notation "Ch" => ChainComplex MC ℕ
local notation "B" => ULift.{0} ℤ
local notation "P" => ModuleCat.UniverseScalarRestriction.freeModules.{0, 0} ℤ

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{0, 0} (R := ℤ)

/-- The actual infinite cyclic group, with its native additive-integer group law. -/
def Γ : GrpCat.{0} := GrpCat.of (Multiplicative ℤ)

def γ (i : ℤ) : Γ := Multiplicative.ofAdd i

/-- The native free functor received through the existing coefficient and chain comparisons. -/
def chainFree : Type ⥤ Ch := P ⋙ DegreeZero.functor (R := ℤ)

local instance : chainFree.Monoidal := by unfold chainFree; infer_instance
local instance : chainFree.LaxBraided := by unfold chainFree; infer_instance

def sourceHopf : Hopf (Type) := Hopf.Types.object Γ

/-- The source chain Hopf object is constructed from the native group Hopf object. -/
def chainHopf : Hopf Ch := Hopf.LocalImage.object chainFree sourceHopf.X

def basis (i : ℤ) : chainHopf.X.X 0 := ModuleCat.freeMk (γ i)

theorem chain_terms_projective (n : ℕ) : Projective (chainHopf.X.X n) := by
  letI : Projective (P.obj (Γ : Type)) :=
    ModuleCat.UniverseScalarRestriction.freeModules_projective ℤ (Γ : Type)
  exact DegreeZero.functor_terms_projective (P.obj (Γ : Type)) n

theorem chain_homology_flat (n : ℕ) : Module.Flat ℤ (chainHopf.X.homology n) := by
  letI : Projective (P.obj (Γ : Type)) :=
    ModuleCat.UniverseScalarRestriction.freeModules_projective ℤ (Γ : Type)
  exact DegreeZero.functor_homology_flat (P.obj (Γ : Type)) n

theorem chain_zeroDifferential : ZeroDifferential chainHopf.X :=
  DegreeZero.functor_zeroDifferential (P.obj (Γ : Type))

/-- Only the actual term and native homology coefficient hypotheses select this object. -/
def eligible : ProjectiveFlat.HopfEligible ℤ where
  obj := chainHopf
  property := ⟨chain_terms_projective, chain_homology_flat⟩

/-- The actual homology Hopf object uses the earned flat-cycle Künneth tensorator. -/
def homologyHopf : Hopf (GradedObject ℕ MC) :=
  (ProjectiveFlat.homologyHopfFunctor ℤ).obj eligible

def degreeIso : homologyHopf.X 0 ≅ chainHopf.X.X 0 :=
  chainHopf.X.zeroDifferentialHomologyIso 0 chain_zeroDifferential

def classOf (i : ℤ) : homologyHopf.X 0 := degreeIso.inv (basis i)

@[simp] theorem degreeIso_classOf (i : ℤ) : degreeIso.hom (classOf i) = basis i :=
  degreeIso.toLinearEquiv.apply_symm_apply _

private theorem freeMk_ne_zero {X : Type} (x : X) :
    (ModuleCat.freeMk x : (ModuleCat.free B).obj X) ≠ 0 := by
  intro h
  have hx := congrArg (fun z : X →₀ B => z x) h
  have h1 : (1 : B) = 0 := by simpa [ModuleCat.freeMk] using hx
  exact one_ne_zero h1

theorem basis_ne_zero (i : ℤ) : basis i ≠ 0 := freeMk_ne_zero (γ i)

theorem classOf_ne_zero (i : ℤ) : classOf i ≠ 0 := by
  intro h
  apply basis_ne_zero i
  simpa only [degreeIso_classOf, map_zero] using congrArg degreeIso.hom h

/-- The actual chain tensorator sends the two native basis vectors to their pair basis vector. -/
theorem chain_tensorator_basis (i j : ℤ) :
    (μ chainFree sourceHopf.X sourceHopf.X).f 0
        (ιTensorObj chainHopf.X chainHopf.X 0 0 0 rfl (basis i ⊗ₜ[ℤ] basis j)) =
      ModuleCat.freeMk (γ i, γ j) := by
  change ((DegreeZero.functor (R := ℤ)).map (μ P sourceHopf.X sourceHopf.X)).f 0
      ((μ (DegreeZero.functor (R := ℤ)) (P.obj sourceHopf.X) (P.obj sourceHopf.X)).f 0
        (ιTensorObj chainHopf.X chainHopf.X 0 0 0 rfl (basis i ⊗ₜ[ℤ] basis j))) = _
  have hι := congrArg (fun f => f (basis i ⊗ₜ[ℤ] basis j))
    (GradedObject.SingleZero.ι_tensorComparisonHom (P.obj sourceHopf.X) (P.obj sourceHopf.X))
  rw [DegreeZero.functor_μ_f, hι, DegreeZero.functor_map_f,
    GradedObject.SingleZero.single_map_zero,
    ModuleCat.UniverseScalarRestriction.freeModules_μ_freeMk_tmul_freeMk]

/-- The source multiplication is the actual integral cyclic group-algebra multiplication. -/
theorem chain_mul_basis (i j : ℤ) :
    (MonObj.mul (X := chainHopf.X)).f 0
        (ιTensorObj chainHopf.X chainHopf.X 0 0 0 rfl (basis i ⊗ₜ[ℤ] basis j)) =
      basis (i + j) := by
  change (chainFree.map (MonObj.mul (X := sourceHopf.X))).f 0
    ((μ chainFree sourceHopf.X sourceHopf.X).f 0
      (ιTensorObj chainHopf.X chainHopf.X 0 0 0 rfl (basis i ⊗ₜ[ℤ] basis j))) = _
  rw [chain_tensorator_basis]
  change P.map (MonObj.mul (X := sourceHopf.X)) (ModuleCat.freeMk (γ i, γ j)) = _
  rw [ModuleCat.UniverseScalarRestriction.freeModules_map_freeMk]
  rfl

/-- The source antipode is the actual inverse-basis map. -/
theorem chain_antipode_basis (i : ℤ) :
    (HopfObj.antipode (X := chainHopf.X)).f 0 (basis i) = basis (-i) := by
  change P.map (HopfObj.antipode (X := sourceHopf.X)) (ModuleCat.freeMk (γ i)) = _
  rw [ModuleCat.UniverseScalarRestriction.freeModules_map_freeMk]
  rfl

private theorem chain_comul_tensorator_basis (i : ℤ) :
    (μ chainFree sourceHopf.X sourceHopf.X).f 0
        ((ComonObj.comul (X := chainHopf.X)).f 0 (basis i)) =
      ModuleCat.freeMk (γ i, γ i) := by
  have h := congrArg (fun f => f.f 0)
    (Bimon.LocalImage.object_comul_tensorator chainFree sourceHopf.toBimon)
  have hv := congrArg (fun f => f (basis i)) h
  simpa only [chainFree, Functor.comp_map, DegreeZero.functor_map_f,
    GradedObject.SingleZero.single_map_zero,
    ModuleCat.UniverseScalarRestriction.freeModules_map_freeMk,
    Hopf.Types.object_comul_apply] using hv

/-- The original group basis vectors are grouplike in the actual chain coproduct. -/
theorem chain_comul_basis (i : ℤ) :
    (ComonObj.comul (X := chainHopf.X)).f 0 (basis i) =
      ιTensorObj chainHopf.X chainHopf.X 0 0 0 rfl (basis i ⊗ₜ[ℤ] basis i) := by
  apply ((HomologicalComplex.eval MC (ComplexShape.down ℕ) 0).mapIso
    (Functor.Monoidal.μIso chainFree sourceHopf.X sourceHopf.X)).toLinearEquiv.injective
  exact (chain_comul_tensorator_basis i).trans (chain_tensorator_basis i i).symm

def tensorDegreeIso : (homologyHopf.X ⊗ homologyHopf.X) 0 ≅
    (chainHopf.X.X ⊗ chainHopf.X.X) 0 :=
  (GradedObject.eval 0).mapIso (GradedObject.Monoidal.tensorIso
    (ZeroDifferential.gradedIso chain_zeroDifferential)
    (ZeroDifferential.gradedIso chain_zeroDifferential))

private theorem tensorDegreeIso_ι (i j : ℤ) :
    tensorDegreeIso.hom
        (GradedObject.Monoidal.ιTensorObj homologyHopf.X homologyHopf.X 0 0 0 rfl
          (classOf i ⊗ₜ[ℤ] classOf j)) =
      ιTensorObj chainHopf.X chainHopf.X 0 0 0 rfl (basis i ⊗ₜ[ℤ] basis j) := by
  have h := GradedObject.Monoidal.ι_tensorHom
    (ZeroDifferential.gradedIso chain_zeroDifferential).hom
    (ZeroDifferential.gradedIso chain_zeroDifferential).hom 0 0 0 rfl
  have hv := congrArg (fun f => f (classOf i ⊗ₜ[ℤ] classOf j)) h
  change tensorDegreeIso.hom
      (GradedObject.Monoidal.ιTensorObj homologyHopf.X homologyHopf.X 0 0 0 rfl
        (classOf i ⊗ₜ[ℤ] classOf j)) =
    ιTensorObj chainHopf.X chainHopf.X 0 0 0 rfl
      (degreeIso.hom (classOf i) ⊗ₜ[ℤ] degreeIso.hom (classOf j)) at hv
  simpa only [degreeIso_classOf] using hv

def product (i j : ℤ) : homologyHopf.X 0 :=
  MonObj.mul (X := homologyHopf.X) 0
    (GradedObject.Monoidal.ιTensorObj homologyHopf.X homologyHopf.X 0 0 0 rfl
      (classOf i ⊗ₜ[ℤ] classOf j))

/-- The actual earned homology multiplication adds the cyclic group exponents. -/
theorem product_eq_classOf (i j : ℤ) : product i j = classOf (i + j) := by
  apply degreeIso.toLinearEquiv.injective
  have h := congrArg (fun f => f 0)
    (ProjectiveFlat.homologyHopfFunctor_mul_degrees ℤ eligible chain_zeroDifferential)
  have hv := congrArg (fun f => f
    (GradedObject.Monoidal.ιTensorObj homologyHopf.X homologyHopf.X 0 0 0 rfl
      (classOf i ⊗ₜ[ℤ] classOf j))) h
  change degreeIso.hom (product i j) = (MonObj.mul (X := chainHopf.X)).f 0
    (tensorDegreeIso.hom
      (GradedObject.Monoidal.ιTensorObj homologyHopf.X homologyHopf.X 0 0 0 rfl
        (classOf i ⊗ₜ[ℤ] classOf j))) at hv
  rw [tensorDegreeIso_ι, chain_mul_basis] at hv
  simpa only [degreeIso_classOf] using hv

/-- The actual earned homology antipode sends the class to its inverse class. -/
theorem antipode_classOf (i : ℤ) :
    HopfObj.antipode (X := homologyHopf.X) 0 (classOf i) = classOf (-i) := by
  apply degreeIso.toLinearEquiv.injective
  have h := congrArg (fun f => f 0)
    (ProjectiveFlat.homologyHopfFunctor_antipode_degrees ℤ eligible chain_zeroDifferential)
  have hv := congrArg (fun f => f (classOf i)) h
  change degreeIso.hom (HopfObj.antipode (X := homologyHopf.X) 0 (classOf i)) =
    (HopfObj.antipode (X := chainHopf.X)).f 0 (degreeIso.hom (classOf i)) at hv
  rw [degreeIso_classOf, chain_antipode_basis] at hv
  simpa only [degreeIso_classOf] using hv

/-- The actual earned homology coproduct is grouplike on these nonzero classes. -/
theorem comul_classOf (i : ℤ) :
    ComonObj.comul (X := homologyHopf.X) 0 (classOf i) =
      GradedObject.Monoidal.ιTensorObj homologyHopf.X homologyHopf.X 0 0 0 rfl
        (classOf i ⊗ₜ[ℤ] classOf i) := by
  apply tensorDegreeIso.toLinearEquiv.injective
  have h := congrArg (fun f => f 0)
    (ProjectiveFlat.homologyHopfFunctor_comul_degrees ℤ eligible chain_zeroDifferential)
  have hv := congrArg (fun f => f (classOf i)) h
  change tensorDegreeIso.hom (ComonObj.comul (X := homologyHopf.X) 0 (classOf i)) =
    (ComonObj.comul (X := chainHopf.X)).f 0 (degreeIso.hom (classOf i)) at hv
  rw [degreeIso_classOf, chain_comul_basis] at hv
  simpa only [tensorDegreeIso_ι] using hv

theorem comul_classOf_ne_zero (i : ℤ) :
    ComonObj.comul (X := homologyHopf.X) 0 (classOf i) ≠ 0 := by
  intro h
  rw [comul_classOf] at h
  have hm := congrArg (fun z => (μ chainFree sourceHopf.X sourceHopf.X).f 0
    (tensorDegreeIso.hom z)) h
  apply freeMk_ne_zero (γ i, γ i)
  simpa only [tensorDegreeIso_ι, chain_tensorator_basis, map_zero] using hm

example : Projective (chainHopf.X.X 0) := chain_terms_projective 0

example : Module.Flat ℤ (chainHopf.X.homology 0) := chain_homology_flat 0

example : classOf 1 ≠ 0 := classOf_ne_zero 1

example : classOf 1 ≠ classOf (-1) := by
  intro h
  have hb : basis 1 = basis (-1) := by
    simpa only [degreeIso_classOf] using congrArg degreeIso.hom h
  have hc := congrArg (fun z : (Γ : Type) →₀ B => z (γ 1)) hb
  norm_num [basis, ModuleCat.freeMk, γ] at hc

example : HopfObj.antipode (X := homologyHopf.X) 0 (classOf 1) = classOf (-1) :=
  antipode_classOf 1

example : product 1 1 = classOf 2 ∧ product 1 1 ≠ 0 := by
  constructor
  · exact product_eq_classOf 1 1
  · rw [product_eq_classOf]
    exact classOf_ne_zero 2

example : ComonObj.comul (X := homologyHopf.X) 0 (classOf 1) =
    GradedObject.Monoidal.ιTensorObj homologyHopf.X homologyHopf.X 0 0 0 rfl
      (classOf 1 ⊗ₜ[ℤ] classOf 1) ∧
    ComonObj.comul (X := homologyHopf.X) 0 (classOf 1) ≠ 0 :=
  ⟨comul_classOf 1, comul_classOf_ne_zero 1⟩

example : MonObj.one (X := homologyHopf.X) ≫ ComonObj.counit (X := homologyHopf.X) =
    𝟙 (𝟙_ (GradedObject ℕ MC)) := BimonObj.one_counit _

end HomologicalComplex.HomologyBialgebra.IntegralCyclicGroupTests
