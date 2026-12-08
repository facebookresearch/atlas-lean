/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyOneDesc

/-!
# Lie and coefficient input maps on native coefficient H₁

A Lie map together with an equivariant linear coefficient map preserves
the tensor action kernel and every explicit CE relation. The earned
presentation therefore defines a map on actual native H₁, characterized
by its tensor-cycle representatives. Lie and coefficient carriers have
independent universes. No comparison or output isomorphism is an input.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

universe u v v' v'' w w' w''

namespace ChevalleyEilenberg.CoefficientHomologyOne

variable (R : Type u) [CommRing R]
variable {L : Type v} [LieRing L] [LieAlgebra R L]
variable {L' : Type v'} [LieRing L'] [LieAlgebra R L']
variable {M : Type w} [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
variable {N : Type w'} [AddCommGroup N] [Module R N]
  [LieRingModule L' N] [LieModule R L' N]

/-- The native tensor map of a Lie input map and a coefficient input map. -/
abbrev tensorInputMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N) :
    L ⊗[R] M →ₗ[R] L' ⊗[R] N := TensorProduct.map f.toLinearMap g

/-- Actual equivariance intertwines the tensor action maps. -/
theorem action_tensorInputMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (p : L ⊗[R] M) :
    action R L' N (tensorInputMap R f g p) = g (action R L M p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | tmul x m =>
      simpa only [tensorInputMap, TensorProduct.map_tmul, action,
        LieModule.toModuleHom_apply] using (h x m).symm
  | add p q hp hq => simpa only [map_add] using congrArg₂ (· + ·) hp hq

/-- The actual tensor input map restricts to the action kernels. -/
def inputCycleMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) :
    TensorCycles R L M →ₗ[R] TensorCycles R L' N :=
  ((tensorInputMap R f g).comp (TensorCycles R L M).subtype).codRestrict _ (fun p => by
    rw [action_tensorInputMap R f g h, p.property, map_zero])

/-- Lie brackets and equivariance preserve the actual degree-two relation tensor. -/
theorem tensorInputMap_relation (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (x y : L) (m : M) :
    tensorInputMap R f g (relationTensor R L M x y m) =
      relationTensor R L' N (f x) (f y) (g m) := by
  simp only [relationTensor, map_add, map_sub, tensorInputMap,
    TensorProduct.map_tmul, LieHom.map_lie, h]

/-- Every actual relation cycle maps to its corresponding target relation cycle. -/
@[simp] theorem inputCycleMap_relation (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (x y : L) (m : M) :
    inputCycleMap R f g h (relationCycle R L M x y m) =
      relationCycle R L' N (f x) (f y) (g m) := by
  apply Subtype.ext
  exact tensorInputMap_relation R f g h x y m

/-- The actual input map preserves the relation spans. -/
theorem inputCycleMap_relationSpan (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) :
    relationSpan R L M ≤ (relationSpan R L' N).comap (inputCycleMap R f g h) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  change inputCycleMap R f g h (relationCycle R L M p.1 p.2.1 p.2.2) ∈ _
  rw [inputCycleMap_relation]
  exact relationCycle_mem R L' N _ _ _

/-- The native quotient map induced by the actual Lie and coefficient inputs. -/
def inputPresentationMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) :
    Presentation R L M →ₗ[R] Presentation R L' N :=
  (relationSpan R L M).mapQ (relationSpan R L' N) (inputCycleMap R f g h)
    (inputCycleMap_relationSpan R f g h)

/-- Actual native H₁ receives the map earned from the tensor-cycle presentation. -/
def inputHomologyMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) :
    (coefficientComplex R L M).homology 1 →ₗ[R] (coefficientComplex R L' N).homology 1 :=
  desc R L M ((classMap R L' N).comp (inputCycleMap R f g h)) (by
    intro x y m
    change classMap R L' N (inputCycleMap R f g h (relationCycle R L M x y m)) = 0
    rw [inputCycleMap_relation, classMap_relationCycle])

/-- The input map preserves the specified actual cycle representatives. -/
@[simp] theorem inputHomologyMap_classMap (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆) (p : TensorCycles R L M) :
    inputHomologyMap R f g h (classMap R L M p) =
      classMap R L' N (inputCycleMap R f g h p) :=
  desc_classMap R L M _ _ p

/-- The actual H₁ input map commutes with the native quotient presentation. -/
theorem inputHomologyMap_presentation (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆)
    (z : (coefficientComplex R L M).homology 1) :
    presentationEquiv R L' N (inputHomologyMap R f g h z) =
      inputPresentationMap R f g h (presentationEquiv R L M z) := by
  obtain ⟨p, rfl⟩ := classMap_surjective R L M z
  rw [inputHomologyMap_classMap, presentationEquiv_classMap, presentationEquiv_classMap]
  rfl

section Composition

variable {L'' : Type v''} [LieRing L''] [LieAlgebra R L'']
variable {P : Type w''} [AddCommGroup P] [Module R P]
  [LieRingModule L'' P] [LieModule R L'' P]

/-- Composition of actual Lie and coefficient inputs gives composition of their native H₁ maps. -/
theorem inputHomologyMap_comp (f : L →ₗ⁅R⁆ L') (g : M →ₗ[R] N)
    (h : ∀ x m, g ⁅x, m⁆ = ⁅f x, g m⁆)
    (f' : L' →ₗ⁅R⁆ L'') (g' : N →ₗ[R] P)
    (h' : ∀ x m, g' ⁅x, m⁆ = ⁅f' x, g' m⁆) :
    (inputHomologyMap R f' g' h').comp (inputHomologyMap R f g h) =
      inputHomologyMap R (f'.comp f) (g'.comp g) (fun x m => by
        change g' (g ⁅x, m⁆) = ⁅f' (f x), g' (g m)⁆
        rw [h, h']) := by
  apply homology_ext
  intro p
  simp only [LinearMap.comp_apply, inputHomologyMap_classMap]
  congr 1
  apply Subtype.ext
  have he : (tensorInputMap R f' g').comp (tensorInputMap R f g) =
      tensorInputMap R (f'.comp f) (g'.comp g) := by
    apply TensorProduct.ext'
    intro x m
    simp only [LinearMap.comp_apply, tensorInputMap, TensorProduct.map_tmul,
      LieHom.comp_apply]
  exact LinearMap.congr_fun he p.val

end Composition

end ChevalleyEilenberg.CoefficientHomologyOne
