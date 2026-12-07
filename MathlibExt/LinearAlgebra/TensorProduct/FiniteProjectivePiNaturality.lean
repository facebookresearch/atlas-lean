/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FiniteProjectivePi

/-!
# Naturality of the finite-projective product comparison

The forward maps are the canonical tensor product comparison. Indexed
module maps and coefficient maps commute with it. Finite projectivity
earns the inverse square through the existing finite-factor equivalence;
no compatibility of chosen finite presentations is required.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped TensorProduct

universe u v v' w z z'

namespace TensorProduct

variable {R : Type u} [CommRing R] {ι : Type w}
  {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type v'} [AddCommGroup N] [Module R N]
  {X : ι → Type z} [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
  {Y : ι → Type z'} [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]

/-- Indexed module maps preserve the actual product comparison without a
flatness or finite-generation hypothesis. -/
theorem piRightHom_family_naturality (g : ∀ i, X i →ₗ[R] Y i) :
    (piRightHom R R M Y).comp ((LinearMap.piMap g).lTensor M) =
      (LinearMap.piMap (fun i => (g i).lTensor M)).comp (piRightHom R R M X) := by
  apply TensorProduct.ext'
  intro m x
  funext i
  rfl

/-- Simultaneous coefficient and indexed module maps give the original
product square, for arbitrary modules and an arbitrary index type. -/
theorem piRightHom_joint_naturality (f : M →ₗ[R] N) (g : ∀ i, X i →ₗ[R] Y i) :
    (piRightHom R R N Y).comp (TensorProduct.map f (LinearMap.piMap g)) =
      (LinearMap.piMap (fun i => TensorProduct.map f (g i))).comp
        (piRightHom R R M X) := by
  apply TensorProduct.ext'
  intro m x
  funext i
  rfl

variable [Module.Finite R M] [Module.Projective R M]
  [Module.Finite R N] [Module.Projective R N]

/-- The earned forward finite-projective equivalences retain the same
simultaneous coefficient and indexed-map square. -/
theorem piRightFiniteFactor_joint_naturality (f : M →ₗ[R] N)
    (g : ∀ i, X i →ₗ[R] Y i) (x : M ⊗[R] (∀ i, X i)) :
    piRightFiniteFactor R Y N (TensorProduct.map f (LinearMap.piMap g) x) =
      LinearMap.piMap (fun i => TensorProduct.map f (g i))
        (piRightFiniteFactor R X M x) :=
  LinearMap.congr_fun (piRightHom_joint_naturality f g) x

/-- Inverse naturality is earned by cancellation of the canonical
forward equivalence, with no output-isomorphism input. -/
theorem piRightFiniteFactor_inverse_naturality (f : M →ₗ[R] N)
    (g : ∀ i, X i →ₗ[R] Y i) (x : ∀ i, M ⊗[R] X i) :
    TensorProduct.map f (LinearMap.piMap g)
        ((piRightFiniteFactor R X M).symm x) =
      (piRightFiniteFactor R Y N).symm
        (LinearMap.piMap (fun i => TensorProduct.map f (g i)) x) := by
  apply (piRightFiniteFactor R Y N).injective
  rw [piRightFiniteFactor_joint_naturality, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The explicit finite-dual-basis inverse is independent of the chosen
presentation: both formulas equal the inverse of the same canonical map. -/
theorem finiteDualBasis_inverse_independent
    (b c : Module.FiniteDualBasis (R := R) (M := M)) :
    FiniteProjective.inverse b X = FiniteProjective.inverse c X := by
  rw [← FiniteProjective.canonical_inverse_formula b X,
    ← FiniteProjective.canonical_inverse_formula c X]

end TensorProduct
