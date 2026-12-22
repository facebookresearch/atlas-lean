/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.CochainTransport

/-!
# Degree-zero Lie–Rinehart cohomology and anchor invariants

The coefficients killed by every anchor derivation form an `R`-subalgebra of `A`.
Degree-zero cohomology is the homology of `0 ⟶ A ⟶ C¹`, with `d₀₁` as the outgoing
arrow. Because there are no incoming boundaries, the homology class of an invariant
coefficient remembers that coefficient itself.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped LieRing

namespace LieRinehartCohomology

universe v

section Invariants

variable (R : Type*) [CommRing R] {A L : Type*} [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieAlgebra R L]
  [LieRinehartAlgebra R A L]

/-- The `R`-subalgebra of coefficients annihilated by every anchor derivation. -/
def anchorInvariants : Subalgebra R A where
  carrier := {a | ∀ x : L, ⁅x, a⁆ = 0}
  zero_mem' := lie_zero
  one_mem' x := by
    simpa only [d₀₁_apply, LinearMap.zero_apply] using
      DFunLike.congr_fun (d₀₁_one R (A := A) (L := L)) x
  add_mem' ha hb x := by rw [lie_add, ha x, hb x, add_zero]
  mul_mem' ha hb x := by
    rw [LieRinehartRing.leibniz_mul_right, ha x, hb x, smul_zero, zero_mul, add_zero]
  algebraMap_mem' r x := by
    have hr : algebraMap R A r = r • (1 : A) := by rw [Algebra.smul_def, mul_one]
    change ⁅x, algebraMap R A r⁆ = 0
    rw [hr, lie_smul]
    have h : ⁅x, (1 : A)⁆ = 0 := by
      simpa only [d₀₁_apply, LinearMap.zero_apply] using
        DFunLike.congr_fun (d₀₁_one R (A := A) (L := L)) x
    rw [h, smul_zero]

/-- Membership means being killed by every anchor action. -/
@[simp] lemma mem_anchorInvariants (a : A) :
    a ∈ anchorInvariants R (A := A) (L := L) ↔ ∀ x : L, ⁅x, a⁆ = 0 := by rfl

/-- Invariants form the same underlying `R`-submodule as the kernel of `d₀₁`. -/
lemma anchorInvariants_toSubmodule :
    (anchorInvariants R (A := A) (L := L)).toSubmodule =
      LinearMap.ker (d₀₁ R (A := A) (L := L)) := by
  ext a
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    ext x
    rw [d₀₁_apply, LinearMap.zero_apply]
    exact (mem_anchorInvariants R (L := L) a).1 h x
  · intro h
    apply (mem_anchorInvariants R (L := L) a).2
    intro x
    simpa only [d₀₁_apply, LinearMap.zero_apply] using DFunLike.congr_fun h x

end Invariants

section Homology

variable (R : Type*) [CommRing R] {A L : Type v} [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieAlgebra R L]
  [LieRinehartAlgebra R A L]

/-- Degree-zero cohomology uses the short complex `0 ⟶ A ⟶ C¹` with outgoing arrow `d₀₁`. -/
@[expose] def zeroDegreeShortComplex : ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk (0 : ModuleCat.of R PUnit.{v + 1} ⟶ ModuleCat.of R A)
    (ModuleCat.ofHom (d₀₁ R (A := A) (L := L))) (by simp)

/-- The incoming arrow at degree zero is zero. -/
@[simp] lemma zeroDegreeShortComplex_f :
    (zeroDegreeShortComplex R (A := A) (L := L)).f = 0 := rfl

/-- The outgoing arrow evaluates to the actual degree-zero coboundary. -/
@[simp] lemma zeroDegreeShortComplex_g (a : A) :
    (zeroDegreeShortComplex R (A := A) (L := L)).g a = d₀₁ R a := rfl

/-- Degree-zero Lie–Rinehart cohomology is the homology of the degree-zero short complex. -/
abbrev lowDegreeH0 : ModuleCat.{v} R := (zeroDegreeShortComplex R (A := A) (L := L)).homology

local notation "S" => zeroDegreeShortComplex R (A := A) (L := L)
local notation "I" => anchorInvariants R (A := A) (L := L)

private def invariantsKer : (I) ≃ₗ[R] LinearMap.ker (S).g.hom :=
  LinearEquiv.ofEq _ _ (anchorInvariants_toSubmodule R)

/-- The cycle of an invariant coefficient is its canonical lift through the kernel isomorphism. -/
def invariantCycle (a : (I)) : (S).cycles :=
  (S).moduleCatCyclesIso.inv (invariantsKer R (A := A) (L := L) a)

/-- Inclusion of the invariant cycle in the middle term gives the original coefficient. -/
@[simp] lemma iCycles_invariantCycle (a : (I)) : (S).iCycles (invariantCycle R a) = a.val := by
  unfold invariantCycle
  rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
  rfl

/-- The class of an invariant coefficient is its cycle under the native homology projection. -/
@[expose] def h0Class (a : (I)) : lowDegreeH0 R (A := A) (L := L) :=
  (S).homologyπ (invariantCycle R a)

/-- Degree-zero cohomology identifies `R`-linearly with the invariant coefficient subalgebra. -/
def h0InvariantsEquiv : lowDegreeH0 R (A := A) (L := L) ≃ₗ[R] (I) :=
  ((S).asIsoHomologyπ (zeroDegreeShortComplex_f R)).toLinearEquiv.symm.trans
    ((S).moduleCatCyclesIso.toLinearEquiv.trans (invariantsKer R (A := A) (L := L)).symm)

/-- The inverse identification is the native class map on invariant coefficients. -/
@[simp] lemma h0InvariantsEquiv_symm_apply (a : (I)) :
    (h0InvariantsEquiv R (A := A) (L := L)).symm a = h0Class R a := by rfl

/-- Reading an invariant coefficient back from its homology class gives the original invariant. -/
@[simp] lemma h0InvariantsEquiv_h0Class (a : (I)) :
    h0InvariantsEquiv R (A := A) (L := L) (h0Class R a) = a := by
  rw [← h0InvariantsEquiv_symm_apply R a, LinearEquiv.apply_symm_apply]

/-- The invariant underlying a class includes into `A` by inverting the homology
projection and then including the resulting cycle. -/
lemma h0InvariantsEquiv_val (c : lowDegreeH0 R (A := A) (L := L)) :
    (h0InvariantsEquiv R (A := A) (L := L) c).val =
      (S).iCycles (((S).asIsoHomologyπ (zeroDegreeShortComplex_f R)).inv c) := by
  change ((S).moduleCatCyclesIso.hom
      (((S).asIsoHomologyπ (zeroDegreeShortComplex_f R)).inv c)).val = _
  rw [← ShortComplex.moduleCatCyclesIso_hom_i_apply]

end Homology

end LieRinehartCohomology

open LieRinehartCohomology

namespace LieRinehartAlgebra.Equiv

universe v

variable {R : Type*} {A₁ A₂ L₁ L₂ : Type v} [CommRing R] [CommRing A₁] [CommRing A₂]
  [Algebra R A₁] [Algebra R A₂]
  [LieRing L₁] [Module A₁ L₁] [LieRingModule L₁ A₁] [LieAlgebra R L₁]
  [LieRing L₂] [Module A₂ L₂] [LieRingModule L₂ A₂] [LieAlgebra R L₂]
  [LieRinehartRing A₁ L₁] [LieRinehartAlgebra R A₁ L₁]
  [LieRinehartRing A₂ L₂] [LieRinehartAlgebra R A₂ L₂]
  {σ : A₁ ≃ₐ[R] A₂} (E : LieRinehartAlgebra.Equiv σ L₁ L₂)

local notation "I₁" => anchorInvariants R (A := A₁) (L := L₁)
local notation "I₂" => anchorInvariants R (A := A₂) (L := L₂)
local notation "S₁" => zeroDegreeShortComplex R (A := A₁) (L := L₁)
local notation "S₂" => zeroDegreeShortComplex R (A := A₂) (L := L₂)

include E in
private lemma invariant_transport (a : (I₁)) : σ a.val ∈ (I₂) := by
  intro y
  rw [← E.apply_inverse_apply y, ← E.map_anchor]
  rw [a.property, map_zero]

/-- Coefficient transport restricts to an algebra equivalence of the invariant subalgebras. -/
def anchorInvariantsEquiv : (I₁) ≃ₐ[R] (I₂) where
  toFun a := ⟨σ a.val, E.invariant_transport a⟩
  invFun b := ⟨σ.symm b.val, E.inverse.invariant_transport b⟩
  left_inv a := Subtype.ext (σ.symm_apply_apply a.val)
  right_inv b := Subtype.ext (σ.apply_symm_apply b.val)
  map_add' a b := Subtype.ext (σ.map_add a.val b.val)
  map_mul' a b := Subtype.ext (σ.map_mul a.val b.val)
  commutes' r := Subtype.ext (σ.commutes r)

/-- On underlying coefficients the restriction sends `a` to `σ a`. -/
@[simp] lemma anchorInvariantsEquiv_val (a : (I₁)) :
    (E.anchorInvariantsEquiv a).val = σ a.val := by rfl

/-- On the degree-zero short complexes the middle component is `σ` and the last
component is the existing transport of one-cochains. -/
def h0TransportShortComplex : (S₁) ⟶ (S₂) where
  τ₁ := 0
  τ₂ := ModuleCat.ofHom σ.toLinearEquiv.toLinearMap
  τ₃ := ModuleCat.ofHom E.oneCochainLinearEquiv.toLinearMap
  comm₁₂ := by
    change (0 : ModuleCat.of R PUnit.{v + 1} ⟶ ModuleCat.of R A₂) =
      (0 : ModuleCat.of R PUnit.{v + 1} ⟶ ModuleCat.of R A₁) ≫
        ModuleCat.ofHom σ.toLinearEquiv.toLinearMap
    exact zero_comp.symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact E.d₀₁_natural (show A₁ from a)

/-- The map on homology of the degree-zero short complexes sends the class of
an invariant coefficient to the class of its image under `σ`. -/
lemma homologyMap_h0Class (a : (I₁)) :
    ShortComplex.homologyMap E.h0TransportShortComplex (h0Class R a) =
      h0Class R (E.anchorInvariantsEquiv a) := by
  let φ := E.h0TransportShortComplex
  have hc : ShortComplex.cyclesMap φ (invariantCycle R a) =
      invariantCycle R (E.anchorInvariantsEquiv a) := by
    apply (ModuleCat.mono_iff_injective (S₂).iCycles).1 inferInstance
    rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i, ConcreteCategory.comp_apply,
      iCycles_invariantCycle, iCycles_invariantCycle]
    rfl
  change ShortComplex.homologyMap φ ((S₁).homologyπ (invariantCycle R a)) = _
  rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply, hc]
  rfl

/-- Under the identification with invariants, the native map on all of `H⁰`
is restriction of the coefficient equivalence. -/
lemma h0InvariantsEquiv_homologyMap (c : lowDegreeH0 R (A := A₁) (L := L₁)) :
    h0InvariantsEquiv R (A := A₂) (L := L₂)
        (ShortComplex.homologyMap E.h0TransportShortComplex c) =
      E.anchorInvariantsEquiv (h0InvariantsEquiv R (A := A₁) (L := L₁) c) := by
  obtain ⟨a, rfl⟩ := (h0InvariantsEquiv R (A := A₁) (L := L₁)).symm.surjective c
  rw [h0InvariantsEquiv_symm_apply, E.homologyMap_h0Class,
    h0InvariantsEquiv_h0Class, h0InvariantsEquiv_h0Class]

end LieRinehartAlgebra.Equiv
