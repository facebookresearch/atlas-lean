/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.DegreeZeroInvariants
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# The action of anchor invariants on first Lie–Rinehart cohomology

An invariant coefficient acts by multiplication in each degree. The scalar
product rules for the two coboundaries give a morphism of the short complex:
the terms involving the derivative of the coefficient vanish. The induced
endomorphisms on first cohomology form a unital action of the invariant subalgebra.
-/

public section

noncomputable section

open CategoryTheory

namespace LieRinehartCohomology

universe v

variable (R : Type*) [CommRing R] {A L : Type v} [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieAlgebra R L]
  [LieRinehartAlgebra R A L]

local notation "S" => lowDegreeShortComplex R (A := A) (L := L)
local notation "I" => anchorInvariants R (A := A) (L := L)

private lemma invariant_d₀₁ (a : (I)) : d₀₁ R (L := L) a.val = 0 := by
  apply LinearMap.ext
  intro x
  rw [d₀₁_apply, LinearMap.zero_apply]
  exact (mem_anchorInvariants R (L := L) a.val).1 a.property x

/-- Multiplication by an invariant commutes with the degree-one coboundary. -/
lemma invariant_d₁₂_smul (a : (I)) (α : OneCochain A L) :
    d₁₂ R (a.val • α) = a.val • d₁₂ R α := by
  rw [d₁₂_smul, invariant_d₀₁ R a, map_zero]
  simp

private def scale {M : Type v} [AddCommGroup M] [Module R M] [Module A M] (a : A)
    (comm : ∀ (r : R) (x : M), a • (r • x) = r • (a • x)) : M →ₗ[R] M where
  toFun x := a • x
  map_add' _ _ := smul_add _ _ _
  map_smul' := comm

private def scaleTwo (a : A) : TwoCochain A L →ₗ[R] TwoCochain A L :=
  scale R a fun r ω ↦ by
    apply twoCochain_ext
    intro x y
    simp only [smul_apply]
    exact smul_comm a r (ω ![x, y])

/-- The chain endomorphism given by scalar multiplication by an anchor invariant
on the lifted coefficients and on one- and two-cochains. -/
def invariantMulShortComplex (a : (I)) : (S) ⟶ (S) where
  τ₁ := ModuleCat.ofHom (scale R a.val (fun r x ↦ smul_comm a.val r x))
  τ₂ := ModuleCat.ofHom (scale R a.val (fun r x ↦ smul_comm a.val r x))
  τ₃ := ModuleCat.ofHom (scaleTwo R a.val)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change d₀₁ R (a.val * b.down) = a.val • d₀₁ R b.down
    rw [d₀₁_mul, invariant_d₀₁ R a, smul_zero, add_zero]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact invariant_d₁₂_smul R a (show OneCochain A L from α)

private theorem chain_one : invariantMulShortComplex R (1 : (I)) = 𝟙 (S) := by
  apply ShortComplex.Hom.ext <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x
  · exact one_smul A (show ULift.{v} A from x)
  · exact one_smul A (show OneCochain A L from x)
  · exact one_smul A (show TwoCochain A L from x)

private theorem chain_zero : invariantMulShortComplex R (0 : (I)) = 0 := by
  apply ShortComplex.Hom.ext <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x
  · exact zero_smul A (show ULift.{v} A from x)
  · exact zero_smul A (show OneCochain A L from x)
  · exact zero_smul A (show TwoCochain A L from x)

private theorem chain_add (a b : (I)) :
    invariantMulShortComplex R (a + b) =
      invariantMulShortComplex R a + invariantMulShortComplex R b := by
  apply ShortComplex.Hom.ext <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x
  · exact add_smul a.val b.val (show ULift.{v} A from x)
  · exact add_smul a.val b.val (show OneCochain A L from x)
  · exact add_smul a.val b.val (show TwoCochain A L from x)

private theorem chain_mul (a b : (I)) :
    invariantMulShortComplex R (a * b) =
      invariantMulShortComplex R b ≫ invariantMulShortComplex R a := by
  apply ShortComplex.Hom.ext <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x
  · exact mul_smul a.val b.val (show ULift.{v} A from x)
  · exact mul_smul a.val b.val (show OneCochain A L from x)
  · exact mul_smul a.val b.val (show TwoCochain A L from x)

private theorem chain_algebraMap (r : R) :
    invariantMulShortComplex R (algebraMap R (I) r) = r • 𝟙 (S) := by
  apply ShortComplex.Hom.ext <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext
  · intro b
    change algebraMap R A r • (show ULift.{v} A from b) = r • b
    exact algebraMap_smul A r (show ULift.{v} A from b)
  · intro α
    change algebraMap R A r • (show OneCochain A L from α) = r • α
    exact algebraMap_smul A r (show OneCochain A L from α)
  · intro ω
    change algebraMap R A r • (show TwoCochain A L from ω) = r • ω
    apply twoCochain_ext
    intro x y
    change (algebraMap R A r • (show TwoCochain A L from ω)) ![x, y] =
      (r • (show TwoCochain A L from ω)) ![x, y]
    exact algebraMap_smul A r ((show TwoCochain A L from ω) ![x, y])

/-- The unital action on first cohomology, as an algebra homomorphism into the
native algebra of `R`-linear endomorphisms. Its value is the induced homology map. -/
def invariantMulH1 : (I) →ₐ[R] Module.End R (lowDegreeH1 R (A := A) (L := L)) where
  toFun a := (ShortComplex.homologyMap (invariantMulShortComplex R a)).hom
  map_one' := by rw [chain_one, ShortComplex.homologyMap_id]; rfl
  map_zero' := by rw [chain_zero, ShortComplex.homologyMap_zero]; rfl
  map_add' a b := by rw [chain_add, ShortComplex.homologyMap_add]; rfl
  map_mul' a b := by rw [chain_mul, ShortComplex.homologyMap_comp]; rfl
  commutes' r := by
    rw [chain_algebraMap, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
    rfl

/-- The endomorphism on first cohomology is the native homology map of the multiplier. -/
lemma invariantMulH1_apply (a : (I)) (c : lowDegreeH1 R (A := A) (L := L)) :
    invariantMulH1 R a c = ShortComplex.homologyMap (invariantMulShortComplex R a) c := by rfl

/-- Multiplying a closed one-cochain by an invariant coefficient preserves closedness. -/
lemma invariant_smul_closed (a : (I)) (α : OneCochain A L) (hα : d₁₂ R α = 0) :
    d₁₂ R (a.val • α) = 0 := by
  rw [invariant_d₁₂_smul R a, hα, smul_zero]

/-- The action on the class of a closed one-cochain is the class represented by
its scalar multiple, expressed using the native kernel lift and homology projection. -/
lemma invariantMulH1_class (a : (I)) (α : OneCochain A L) (hα : d₁₂ R α = 0) :
    invariantMulH1 R a ((S).homologyπ
      ((S).moduleCatCyclesIso.inv ⟨α, LinearMap.mem_ker.mpr hα⟩)) =
    (S).homologyπ ((S).moduleCatCyclesIso.inv
      ⟨a.val • α, LinearMap.mem_ker.mpr (invariant_smul_closed R a α hα)⟩) := by
  let φ := invariantMulShortComplex R a
  let z : LinearMap.ker (S).g.hom := ⟨α, LinearMap.mem_ker.mpr hα⟩
  let z' : LinearMap.ker (S).g.hom :=
    ⟨a.val • α, LinearMap.mem_ker.mpr (invariant_smul_closed R a α hα)⟩
  change ShortComplex.homologyMap φ ((S).homologyπ ((S).moduleCatCyclesIso.inv z)) =
    (S).homologyπ ((S).moduleCatCyclesIso.inv z')
  have hc : ShortComplex.cyclesMap φ ((S).moduleCatCyclesIso.inv z) =
      (S).moduleCatCyclesIso.inv z' := by
    apply (ModuleCat.mono_iff_injective (S).iCycles).1 inferInstance
    rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i, ConcreteCategory.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply, hc]

end LieRinehartCohomology
