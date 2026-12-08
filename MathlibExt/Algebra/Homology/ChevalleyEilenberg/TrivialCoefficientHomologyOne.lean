/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyOneDesc
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyOneInputMaps
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyOneAbelianization

/-!
# First CE homology with arbitrary trivial coefficients

If the Lie action on the coefficient module is trivial, every tensor
in degree one is a cycle. The degree-two relations are precisely the
bracket tensors. Native quotient descent and the tensor universal
property identify actual H₁ with the Lie abelianization tensored with
the coefficient module. This degree-one comparison needs no flatness
of the Lie algebra, its homology, or the coefficient module.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

universe u v w w'

namespace ChevalleyEilenberg.CoefficientHomologyOne.Trivial

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M] [LieModule.IsTrivial L M]
local notation "C" => coefficientComplex R L M
local notation "D" => HomologyOne.derivedSubmodule R L
local notation "A" => HomologyOne.Abelianization R L

/-- Trivial coefficients make the actual tensor action map zero. -/
theorem action_zero (p : L ⊗[R] M) : action R L M p = 0 := by
  induction p using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul x m => simp only [action, LieModule.toModuleHom_apply, trivial_lie_zero]
  | add p q hp hq => rw [map_add, hp, hq, add_zero]

/-- Every tensor is an actual cycle when the coefficient action is trivial. -/
def tensorCycles : L ⊗[R] M →ₗ[R] TensorCycles R L M :=
  (LinearMap.id : L ⊗[R] M →ₗ[R] L ⊗[R] M).codRestrict _ (action_zero R L M)

/-- The actual native class map on all degree-one tensors with trivial coefficients. -/
def tensorClassMap : L ⊗[R] M →ₗ[R] C.homology 1 :=
  (classMap R L M).comp (tensorCycles R L M)

/-- Every actual tensor cycle is the trivial-action cycle on its underlying tensor. -/
theorem tensorClassMap_cycle (p : TensorCycles R L M) :
    tensorClassMap R L M p.val = classMap R L M p := rfl

/-- Under trivial action the actual degree-two relation is just the bracket tensor. -/
theorem relationTensor_eq (x y : L) (m : M) :
    relationTensor R L M x y m = ⁅x, y⁆ ⊗ₜ[R] m := by
  simp only [relationTensor, trivial_lie_zero, TensorProduct.tmul_zero, add_zero, sub_zero]

/-- Native tensor classes annihilate bracket tensors without any coefficient flatness. -/
@[simp] theorem tensorClassMap_bracket (x y : L) (m : M) :
    tensorClassMap R L M (⁅x, y⁆ ⊗ₜ[R] m) = 0 := by
  have h : tensorCycles R L M (⁅x, y⁆ ⊗ₜ[R] m) = relationCycle R L M x y m := by
    apply Subtype.ext
    exact (relationTensor_eq R L M x y m).symm
  change classMap R L M (tensorCycles R L M (⁅x, y⁆ ⊗ₜ[R] m)) = 0
  rw [h, classMap_relationCycle]

/-- The native tensor pairing vanishes on the full derived Lie submodule. -/
theorem derived_le_ker_pairing : D ≤ (TensorProduct.curry (tensorClassMap R L M)).ker := by
  rw [HomologyOne.derivedSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, y, rfl⟩
  apply LinearMap.ext
  intro m
  exact tensorClassMap_bracket R L M x y m

/-- The earned map from the native abelianization tensor to actual coefficient H₁. -/
def fromTensor : A ⊗[R] M →ₗ[R] C.homology 1 :=
  TensorProduct.lift (D.liftQ (TensorProduct.curry (tensorClassMap R L M))
    (derived_le_ker_pairing R L M))

/-- The quotient-tensor map retains the actual native tensor class of every Lie representative. -/
@[simp] theorem fromTensor_mkQ_tmul (x : L) (m : M) :
    fromTensor R L M (D.mkQ x ⊗ₜ[R] m) = tensorClassMap R L M (x ⊗ₜ[R] m) := by
  rw [fromTensor, TensorProduct.lift.tmul]
  exact congrArg (fun f => f m)
    (LinearMap.congr_fun (D.liftQ_mkQ (TensorProduct.curry (tensorClassMap R L M)) _) x)

private def quotientPairing : L →ₗ[R] M →ₗ[R] A ⊗[R] M :=
  (TensorProduct.mk R A M).comp D.mkQ

private theorem quotientPairing_relation (x y : L) (m : M) :
    quotientPairing R L M ⁅x, y⁆ m + quotientPairing R L M y ⁅x, m⁆ =
      quotientPairing R L M x ⁅y, m⁆ := by
  have h : D.mkQ ⁅x, y⁆ = 0 :=
    Submodule.Quotient.eq_zero_iff_mem.mpr (HomologyOne.lie_mem_derivedSubmodule R L x y)
  change D.mkQ ⁅x, y⁆ ⊗ₜ[R] m + D.mkQ y ⊗ₜ[R] ⁅x, m⁆ = D.mkQ x ⊗ₜ[R] ⁅y, m⁆
  simp only [h, trivial_lie_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

/-- The actual native H₁ map to the Lie abelianization tensor, earned by bilinear CE descent. -/
def toTensor : C.homology 1 →ₗ[R] A ⊗[R] M :=
  bilinearDesc R L M (quotientPairing R L M) (quotientPairing_relation R L M)

/-- The earned comparison evaluates actual tensor classes by the native Lie quotient. -/
@[simp] theorem toTensor_tensorClassMap_tmul (x : L) (m : M) :
    toTensor R L M (tensorClassMap R L M (x ⊗ₜ[R] m)) = D.mkQ x ⊗ₜ[R] m := by
  change bilinearDesc R L M (quotientPairing R L M) _
    (classOf R L M x m (trivial_lie_zero x m)) = _
  rw [bilinearDesc_classOf]
  rfl

/-- The two earned tensor maps are inverse on all actual tensor-cycle classes. -/
theorem fromTensor_toTensor_tensorClassMap (p : L ⊗[R] M) :
    fromTensor R L M (toTensor R L M (tensorClassMap R L M p)) = tensorClassMap R L M p := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x m => rw [toTensor_tensorClassMap_tmul, fromTensor_mkQ_tmul]
  | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq

/-- The actual native homology-to-tensor map has the earned tensor-to-homology inverse. -/
theorem fromTensor_toTensor (z : C.homology 1) :
    fromTensor R L M (toTensor R L M z) = z := by
  obtain ⟨p, rfl⟩ := classMap_surjective R L M z
  rw [← tensorClassMap_cycle]
  exact fromTensor_toTensor_tensorClassMap R L M p.val

/-- The reverse composite is the identity on the native abelianization tensor. -/
theorem toTensor_fromTensor (p : A ⊗[R] M) :
    toTensor R L M (fromTensor R L M p) = p := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a m =>
      obtain ⟨x, rfl⟩ := D.mkQ_surjective a
      rw [fromTensor_mkQ_tmul, toTensor_tensorClassMap_tmul]
  | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq

/-- Native H₁ with arbitrary trivial coefficients is the Lie abelianization tensor. -/
def tensorEquiv : C.homology 1 ≃ₗ[R] A ⊗[R] M :=
  LinearEquiv.ofLinearMap (toTensor R L M) (fromTensor R L M)
    (by ext p; exact toTensor_fromTensor R L M p)
    (by ext z; exact fromTensor_toTensor R L M z)

/-- The unrestricted degree-one tensor comparison retains the actual representative formula. -/
@[simp] theorem tensorEquiv_tensorClassMap_tmul (x : L) (m : M) :
    tensorEquiv R L M (tensorClassMap R L M (x ⊗ₜ[R] m)) = D.mkQ x ⊗ₜ[R] m :=
  toTensor_tensorClassMap_tmul R L M x m

section Naturality

variable {N : Type w'} [AddCommGroup N] [Module R N]
  [LieRingModule L N] [LieModule R L N] [LieModule.IsTrivial L N]

/-- The unrestricted degree-one comparison is natural in arbitrary linear maps of trivial coefficients. -/
theorem tensorEquiv_naturality (g : M →ₗ[R] N) (z : C.homology 1) :
    tensorEquiv R L N (inputHomologyMap R (LieHom.id : L →ₗ⁅R⁆ L) g
      (fun x m => by simp only [trivial_lie_zero, map_zero]) z) =
        g.lTensor A (tensorEquiv R L M z) := by
  have h : ∀ p : L ⊗[R] M,
      tensorEquiv R L N (inputHomologyMap R (LieHom.id : L →ₗ⁅R⁆ L) g
        (fun x m => by simp only [trivial_lie_zero, map_zero]) (tensorClassMap R L M p)) =
          g.lTensor A (tensorEquiv R L M (tensorClassMap R L M p)) := by
    intro p
    induction p using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x m =>
        change tensorEquiv R L N (inputHomologyMap R (LieHom.id : L →ₗ⁅R⁆ L) g _
          (classMap R L M (tensorCycles R L M (x ⊗ₜ[R] m)))) = _
        rw [inputHomologyMap_classMap]
        change tensorEquiv R L N (tensorClassMap R L N (x ⊗ₜ[R] g m)) = _
        rw [tensorEquiv_tensorClassMap_tmul, tensorEquiv_tensorClassMap_tmul,
          LinearMap.lTensor_tmul]
    | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq
  obtain ⟨p, rfl⟩ := classMap_surjective R L M z
  rw [← tensorClassMap_cycle]
  exact h p.val

end Naturality

end ChevalleyEilenberg.CoefficientHomologyOne.Trivial
