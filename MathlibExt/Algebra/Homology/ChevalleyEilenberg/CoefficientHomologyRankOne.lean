/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CyclicLieCoefficientRelations
public import Mathlib.Algebra.Lie.Abelian

/-!
# Native coefficient H₁ of a free rank-one Lie algebra

For a free rank-one Lie algebra, tensor action-kernel coordinates
identify actual coefficient H₁ with the native maximal trivial
Lie submodule. Equivalently, these are the coefficients killed by
the chosen generator's action operator. The relation span vanishes
by an earned calculation, and the homology comparison retains
the actual generator-cycle classes. Coefficients may have torsion.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

universe u v w

namespace ChevalleyEilenberg.CoefficientHomologyOne

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
variable (e : R ≃ₗ[R] L)
local notation "C" => coefficientComplex R L M

/-- The actual action operator of the chosen rank-one generator. -/
def cyclicOperator : M →ₗ[R] M := LieModule.toEnd R L M (e 1)

/-- The rank-one action operator is the native Lie action. -/
@[simp] theorem cyclicOperator_apply (m : M) :
    cyclicOperator R L M e m = ⁅e 1, m⁆ := rfl

/-- The native rank-one tensor equivalence, with no coefficient flatness input. -/
def cyclicTensorEquiv : L ⊗[R] M ≃ₗ[R] M :=
  e.symm.rTensor M ≪≫ₗ TensorProduct.lid R M

/-- Rank-one tensor coordinates evaluate by the actual scalar coordinate. -/
@[simp] theorem cyclicTensorEquiv_tmul (x : L) (m : M) :
    cyclicTensorEquiv R L M e (x ⊗ₜ[R] m) = e.symm x • m := by
  simp only [cyclicTensorEquiv, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
    TensorProduct.lid_tmul]

/-- The inverse rank-one tensor coordinate is the actual chosen-generator tensor. -/
@[simp] theorem cyclicTensorEquiv_symm_apply (m : M) :
    (cyclicTensorEquiv R L M e).symm m = e 1 ⊗ₜ[R] m := by
  apply (cyclicTensorEquiv R L M e).injective
  rw [LinearEquiv.apply_symm_apply, cyclicTensorEquiv_tmul,
    LinearEquiv.symm_apply_apply, one_smul]

/-- Tensor action becomes the actual chosen-generator operator. -/
theorem action_eq_cyclicOperator (p : L ⊗[R] M) :
    action R L M p = cyclicOperator R L M e (cyclicTensorEquiv R L M e p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul x m =>
      obtain ⟨r, rfl⟩ := e.surjective x
      simp only [action, LieModule.toModuleHom_apply, cyclicTensorEquiv_tmul,
        LinearEquiv.symm_apply_apply, map_smul, cyclicOperator_apply]
      rw [cyclicGenerator_scalar R L e r, smul_lie]
  | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq

/-- The native invariant submodule is the kernel of the chosen-generator action. -/
theorem mem_cyclic_invariants_iff (m : M) :
    m ∈ LieModule.maxTrivSubmodule R L M ↔ cyclicOperator R L M e m = 0 := by
  constructor
  · intro hm
    exact hm (e 1)
  · intro hm x
    obtain ⟨r, rfl⟩ := e.surjective x
    rw [cyclicGenerator_scalar R L e r, smul_lie, ← cyclicOperator_apply, hm, smul_zero]

/-- Tensor action-kernel coordinates are exactly the native invariant coefficients. -/
def cyclicInvariantEquiv : TensorCycles R L M ≃ₗ[R] LieModule.maxTrivSubmodule R L M where
  toFun p := ⟨cyclicTensorEquiv R L M e p, (mem_cyclic_invariants_iff R L M e _).mpr
    ((action_eq_cyclicOperator R L M e p).symm.trans p.property)⟩
  invFun m := ⟨(cyclicTensorEquiv R L M e).symm m, by
    rw [action_eq_cyclicOperator, LinearEquiv.apply_symm_apply]
    exact m.property (e 1)⟩
  left_inv p := by
    apply Subtype.ext
    exact (cyclicTensorEquiv R L M e).symm_apply_apply p.val
  right_inv m := by
    apply Subtype.ext
    exact (cyclicTensorEquiv R L M e).apply_symm_apply m.val
  map_add' p q := by apply Subtype.ext; exact map_add _ _ _
  map_smul' r p := by apply Subtype.ext; exact map_smul _ _ _

/-- Actual native coefficient H₁ is the native invariant submodule for a free rank-one Lie algebra. -/
def rankOneEquiv : C.homology 1 ≃ₗ[R] LieModule.maxTrivSubmodule R L M :=
  (cycleClassEquiv R L M (cyclic_relationSpan_eq_bot R L M e)).symm ≪≫ₗ
    cyclicInvariantEquiv R L M e

/-- The rank-one homology comparison retains the actual tensor-cycle representative. -/
@[simp] theorem rankOneEquiv_classMap (p : TensorCycles R L M) :
    rankOneEquiv R L M e (classMap R L M p) = cyclicInvariantEquiv R L M e p := by
  change cyclicInvariantEquiv R L M e
    ((cycleClassEquiv R L M (cyclic_relationSpan_eq_bot R L M e)).symm
      (cycleClassEquiv R L M (cyclic_relationSpan_eq_bot R L M e) p)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Every invariant coefficient gives its actual chosen-generator cycle class under the inverse. -/
@[simp] theorem rankOneEquiv_symm_apply (m : LieModule.maxTrivSubmodule R L M) :
    (rankOneEquiv R L M e).symm m = classOf R L M (e 1) m (m.property (e 1)) := by
  change classMap R L M ((cyclicInvariantEquiv R L M e).symm m) =
    classMap R L M (pureCycle R L M (e 1) m _)
  congr 1
  apply Subtype.ext
  exact cyclicTensorEquiv_symm_apply R L M e m.val

/-- The comparison evaluates an invariant generator cycle to that invariant coefficient. -/
@[simp] theorem rankOneEquiv_classOf (m : LieModule.maxTrivSubmodule R L M) :
    rankOneEquiv R L M e (classOf R L M (e 1) m (m.property (e 1))) = m := by
  rw [← rankOneEquiv_symm_apply, LinearEquiv.apply_symm_apply]

end ChevalleyEilenberg.CoefficientHomologyOne
