/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroNaturality
public import Mathlib.Algebra.Lie.Abelian

/-!
# Native CE degree-zero homology of trivial Lie coefficients

When the actual coefficient Lie action is trivial, the identity
coefficient map annihilates every action value. Its universal native CE
homology descent is inverse to the actual coefficient class map. Thus
degree-zero CE homology is naturally the coefficient module even when
the Lie algebra itself is nonabelian and neither module is flat.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ChevalleyEilenberg.CoefficientHomologyZero

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M] [LieModule.IsTrivial L M]
local notation "C" => coefficientComplex R L M

/-- The actual identity coefficient map descends to native CE homology for trivial action. -/
def trivialActionRead : C.homology 0 →ₗ[R] M :=
  desc R L M M LinearMap.id (fun x m => LieModule.IsTrivial.trivial x m)

/-- The native trivial-action comparison reads every actual coefficient representative. -/
@[simp] theorem trivialActionRead_classOf (m : M) :
    trivialActionRead R L M (classOf R L M m) = m := desc_classOf R L M M _ _ m

/-- Every actual trivial-action homology class is recovered from its coefficient value. -/
theorem classOf_trivialActionRead (z : C.homology 0) :
    classOf R L M (trivialActionRead R L M z) = z := by
  obtain ⟨m, rfl⟩ := classMap_surjective R L M z
  rw [trivialActionRead_classOf]

/-- Actual native CE degree-zero homology with trivial Lie coefficients is the coefficient module. -/
def trivialActionEquiv : C.homology 0 ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap (trivialActionRead R L M) (classMap R L M)
    (by ext m; exact trivialActionRead_classOf R L M m)
    (by ext z; exact classOf_trivialActionRead R L M z)

/-- The actual native trivial-action equivalence retains the coefficient class representative. -/
@[simp] theorem trivialActionEquiv_classOf (m : M) :
    trivialActionEquiv R L M (classOf R L M m) = m := trivialActionRead_classOf R L M m

section CoefficientMaps

variable {M N : Type w}
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [LieModule.IsTrivial L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [LieModule.IsTrivial L N]

/-- The actual degree-zero trivial-action equivalence is natural in native coefficient maps. -/
theorem trivialActionEquiv_naturality (f : M →ₗ⁅R,L⁆ N) :
    (trivialActionEquiv R L N).toLinearMap.comp
        (HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 0).hom =
      f.toLinearMap.comp (trivialActionEquiv R L M).toLinearMap := by
  apply homology_ext R L M N
  intro m
  simp only [LinearMap.comp_apply, classOf_naturality, trivialActionEquiv_classOf]

end CoefficientMaps

end ChevalleyEilenberg.CoefficientHomologyZero
