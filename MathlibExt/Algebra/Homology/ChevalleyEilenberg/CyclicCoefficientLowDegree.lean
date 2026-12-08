/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyRankOne
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyOneNaturality
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroNaturality

/-!
# The kernel and cokernel description of cyclic coefficient homology

For a free rank-one Lie algebra, H₁ is the native invariant submodule
and H₀ is the cokernel of the actual generator action operator. Native
coefficient homology maps agree with the corresponding invariant maps.
The coefficient module is arbitrary; a nonzero action may produce
different torsion behavior in degree zero and degree one.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u v w

namespace ChevalleyEilenberg.CoefficientHomologyOne

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
variable (e : R ≃ₗ[R] L)

/-- The entire Lie-action span is the range of the actual chosen-generator operator. -/
theorem cyclic_actionSpan_eq_range :
    CoefficientHomologyZero.actionSpan R L M = (cyclicOperator R L M e).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, m⟩, rfl⟩
    obtain ⟨r, rfl⟩ := e.surjective x
    refine ⟨r • m, ?_⟩
    rw [map_smul, cyclicOperator_apply, cyclicGenerator_scalar R L e r, smul_lie]
  · rintro _ ⟨m, rfl⟩
    exact CoefficientHomologyZero.lie_mem_actionSpan R L M (e 1) m

/-- Actual coefficient H₀ is the native cokernel quotient of the generator's action. -/
def cyclicZeroEquiv : (coefficientComplex R L M).homology 0 ≃ₗ[R]
    M ⧸ (cyclicOperator R L M e).range :=
  CoefficientHomologyZero.coinvariantsEquiv R L M ≪≫ₗ
    Submodule.Quotient.equiv (CoefficientHomologyZero.actionSpan R L M)
      (cyclicOperator R L M e).range (LinearEquiv.refl R M)
      (by simpa using cyclic_actionSpan_eq_range R L M e)

/-- The cyclic cokernel comparison keeps each actual coefficient class. -/
@[simp] theorem cyclicZeroEquiv_classOf (m : M) :
    cyclicZeroEquiv R L M e (CoefficientHomologyZero.classOf R L M m) =
      (cyclicOperator R L M e).range.mkQ m := by
  change Submodule.Quotient.equiv _ _ (LinearEquiv.refl R M) _
    (CoefficientHomologyZero.coinvariantsEquiv R L M
      (CoefficientHomologyZero.classOf R L M m)) = _
  rw [CoefficientHomologyZero.coinvariantsEquiv_classOf]
  rfl

section Naturality

variable {M N : Type w} [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- A native coefficient map intertwines the actual chosen-generator operators. -/
theorem cyclicOperator_naturality (f : M →ₗ⁅R,L⁆ N) (m : M) :
    f (cyclicOperator R L M e m) = cyclicOperator R L N e (f m) :=
  f.map_lie (e 1) m

/-- Native H₁ sends an invariant generator class to the mapped invariant generator class. -/
theorem rankOneEquiv_symm_naturality (f : M →ₗ⁅R,L⁆ N)
    (m : LieModule.maxTrivSubmodule R L M) :
    HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 1
      ((rankOneEquiv R L M e).symm m) =
        (rankOneEquiv R L N e).symm (LieModule.maxTrivHom f m) := by
  rw [rankOneEquiv_symm_apply, rankOneEquiv_symm_apply]
  change HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 1
    (classMap R L M (pureCycle R L M (e 1) m _)) =
      classMap R L N (pureCycle R L N (e 1) (f m) _)
  rw [classMap_naturality]
  congr 1
  apply Subtype.ext
  rfl

/-- The native homology map becomes the native maximal-trivial-submodule map under the earned comparison. -/
theorem rankOneEquiv_naturality (f : M →ₗ⁅R,L⁆ N)
    (z : (coefficientComplex R L M).homology 1) :
    rankOneEquiv R L N e (HomologicalComplex.homologyMap (coefficientComplexMap R L M f) 1 z) =
      LieModule.maxTrivHom f (rankOneEquiv R L M e z) := by
  obtain ⟨m, rfl⟩ := (rankOneEquiv R L M e).symm.surjective z
  rw [rankOneEquiv_symm_naturality, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end Naturality

end ChevalleyEilenberg.CoefficientHomologyOne
