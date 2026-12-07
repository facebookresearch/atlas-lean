/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyOnePresentation

/-!
# Universal descent from CE coefficient one-cycles

A linear map out of the tensor action kernel descends uniquely to native
first coefficient homology exactly when it annihilates the explicit
degree-two relations. In particular, a balanced bilinear pairing whose
values satisfy the signed CE relation has a specified native descent.
The target module has an independent universe. There is no extension
assumption on pairings defined only on the action kernel.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

universe u v w w'

namespace ChevalleyEilenberg.CoefficientHomologyOne

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable (M : Type w) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]
variable {N : Type w'} [AddCommGroup N] [Module R N]
local notation "C" => coefficientComplex R L M

/-- Killing the generating relation cycles kills the entire actual relation span. -/
theorem relationSpan_le_ker (f : TensorCycles R L M →ₗ[R] N)
    (hf : ∀ x y m, f (relationCycle R L M x y m) = 0) :
    relationSpan R L M ≤ f.ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  exact hf p.1 p.2.1 p.2.2

/-- The unique native H₁ descent of a linear cycle pairing that kills all CE relations. -/
def desc (f : TensorCycles R L M →ₗ[R] N)
    (hf : ∀ x y m, f (relationCycle R L M x y m) = 0) : C.homology 1 →ₗ[R] N :=
  ((relationSpan R L M).liftQ f (relationSpan_le_ker R L M f hf)).comp
    (presentationEquiv R L M).toLinearMap

/-- The descent has its prescribed value on every actual tensor-cycle class. -/
@[simp] theorem desc_classMap (f : TensorCycles R L M →ₗ[R] N)
    (hf : ∀ x y m, f (relationCycle R L M x y m) = 0) (p : TensorCycles R L M) :
    desc R L M f hf (classMap R L M p) = f p := by
  change (relationSpan R L M).liftQ f _
    (presentationEquiv R L M (classMap R L M p)) = _
  rw [presentationEquiv_classMap]
  exact LinearMap.congr_fun ((relationSpan R L M).liftQ_mkQ f _) p

/-- Actual tensor cycles determine a linear map out of native first coefficient homology. -/
theorem homology_ext {f g : C.homology 1 →ₗ[R] N}
    (h : ∀ p, f (classMap R L M p) = g (classMap R L M p)) : f = g := by
  ext z
  obtain ⟨p, rfl⟩ := classMap_surjective R L M z
  exact h p

/-- Any map with the prescribed values on cycle classes is the earned descent. -/
theorem desc_unique (f : TensorCycles R L M →ₗ[R] N)
    (hf : ∀ x y m, f (relationCycle R L M x y m) = 0)
    (g : C.homology 1 →ₗ[R] N) (hg : ∀ p, g (classMap R L M p) = f p) :
    g = desc R L M f hf := by
  apply homology_ext
  intro p
  rw [hg, desc_classMap]

/-- A linear cycle pairing descends if and only if it kills every explicit CE relation. -/
theorem exists_descent_iff (f : TensorCycles R L M →ₗ[R] N) :
    (∃ g : C.homology 1 →ₗ[R] N, ∀ p, g (classMap R L M p) = f p) ↔
      ∀ x y m, f (relationCycle R L M x y m) = 0 := by
  constructor
  · rintro ⟨g, hg⟩ x y m
    rw [← hg, classMap_relationCycle, map_zero]
  · intro hf
    exact ⟨desc R L M f hf, desc_classMap R L M f hf⟩

/-- A balanced bilinear CE pairing restricts to an actual tensor-cycle pairing. -/
def bilinearCyclePairing (f : L →ₗ[R] M →ₗ[R] N) : TensorCycles R L M →ₗ[R] N :=
  (TensorProduct.lift f).comp (TensorCycles R L M).subtype

/-- The signed bilinear CE identity annihilates the actual relation generators. -/
theorem bilinearCyclePairing_relation (f : L →ₗ[R] M →ₗ[R] N)
    (hf : ∀ x y m, f ⁅x, y⁆ m + f y ⁅x, m⁆ = f x ⁅y, m⁆) (x y : L) (m : M) :
    bilinearCyclePairing R L M f (relationCycle R L M x y m) = 0 := by
  change TensorProduct.lift f (relationTensor R L M x y m) = 0
  simp only [relationTensor, map_add, map_sub, TensorProduct.lift.tmul]
  rw [hf, sub_self]

/-- A balanced bilinear pairing satisfying the CE identity earns a native H₁ map. -/
def bilinearDesc (f : L →ₗ[R] M →ₗ[R] N)
    (hf : ∀ x y m, f ⁅x, y⁆ m + f y ⁅x, m⁆ = f x ⁅y, m⁆) : C.homology 1 →ₗ[R] N :=
  desc R L M (bilinearCyclePairing R L M f)
    (bilinearCyclePairing_relation R L M f hf)

/-- The bilinear descent computes on the native class of an action-annihilated pure tensor. -/
@[simp] theorem bilinearDesc_classOf (f : L →ₗ[R] M →ₗ[R] N)
    (hf : ∀ x y m, f ⁅x, y⁆ m + f y ⁅x, m⁆ = f x ⁅y, m⁆)
    (x : L) (m : M) (h : ⁅x, m⁆ = 0) :
    bilinearDesc R L M f hf (classOf R L M x m h) = f x m := by
  rw [bilinearDesc, desc_classMap]
  exact TensorProduct.lift.tmul f x m

end ChevalleyEilenberg.CoefficientHomologyOne
