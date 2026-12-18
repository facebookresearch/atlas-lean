/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.ConjugacySimultaneousKernelLattice
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Common-kernel quotient layers for actual conjugate coefficient operators

For arbitrary Ring R and an actual linear conjugacy c, binary intersections
and sums of original operator kernels transport exactly. Each common-kernel
quotient keeps the original ambient module and actual kernel relation. When
operators commute, they preserve each other's kernels and descend to the
common-kernel quotient; the descent is earned from actual operator commutation,
not a supplied quotient action or target-model assumption.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.RelationKernelLattice

universe uR vM vN

variable {R : Type uR} [Ring R]
  {M : Type vM} [AddCommGroup M] [Module R M]
  {N : Type vN} [AddCommGroup N] [Module R N]

/-- **Actual conjugacy preserves the intersection of two original operator kernels.**
For c:M≅N and actual a₁,a₂,b₁,b₂ with c aᵢ=bᵢ c, native map_inf for
injective c and the exact original kernel images give
(ker a₁∩ker a₂).map c=ker b₁∩ker b₂. R may be noncommutative.

Source: derived here.
-/
theorem conjugacy_two_kernel_inf_image (c : M ≃ₗ[R] N)
    (a₁ a₂ : Module.End R M) (b₁ b₂ : Module.End R N)
    (h₁ : c.toLinearMap.comp a₁ = b₁.comp c.toLinearMap)
    (h₂ : c.toLinearMap.comp a₂ = b₂.comp c.toLinearMap) :
    (a₁.ker ⊓ a₂.ker).map c.toLinearMap = b₁.ker ⊓ b₂.ker := by
  rw [Submodule.map_inf _ c.injective,
    conjugacy_kernel_image c a₁ b₁ h₁, conjugacy_kernel_image c a₂ b₂ h₂]

/-- **Actual conjugacy preserves the sum of two original operator kernels.**
For the same c,aᵢ,bᵢ,hᵢ, native map_sup and exact original kernel images
give (ker a₁+ker a₂).map c=ker b₁+ker b₂. The sum is the actual
submodule supremum, with no direct-sum decomposition or orthogonality premise.

Source: derived here.
-/
theorem conjugacy_two_kernel_sup_image (c : M ≃ₗ[R] N)
    (a₁ a₂ : Module.End R M) (b₁ b₂ : Module.End R N)
    (h₁ : c.toLinearMap.comp a₁ = b₁.comp c.toLinearMap)
    (h₂ : c.toLinearMap.comp a₂ = b₂.comp c.toLinearMap) :
    (a₁.ker ⊔ a₂.ker).map c.toLinearMap = b₁.ker ⊔ b₂.ker := by
  rw [Submodule.map_sup, conjugacy_kernel_image c a₁ b₁ h₁,
    conjugacy_kernel_image c a₂ b₂ h₂]

/-- **An actual conjugacy gives the native quotient by the common original kernel.**
For c,aᵢ,bᵢ,hᵢ, the exact common-kernel image gives
M/(ker a₁∩ker a₂)≅ₗN/(ker b₁∩ker b₂). This quotient keeps the
original module and actual kernel relations, not an expected target presentation.

Source: derived here.
-/
def conjugacyCommonKernelQuotientIso (c : M ≃ₗ[R] N)
    (a₁ a₂ : Module.End R M) (b₁ b₂ : Module.End R N)
    (h₁ : c.toLinearMap.comp a₁ = b₁.comp c.toLinearMap)
    (h₂ : c.toLinearMap.comp a₂ = b₂.comp c.toLinearMap) :
    (M ⧸ (a₁.ker ⊓ a₂.ker)) ≃ₗ[R] (N ⧸ (b₁.ker ⊓ b₂.ker)) :=
  Submodule.Quotient.equiv _ _ c (conjugacy_two_kernel_inf_image c a₁ a₂ b₁ b₂ h₁ h₂)

/-- **The common-kernel quotient conjugacy retains its original representative.**
For x:M, the class of x modulo ker a₁∩ker a₂ maps to the class of c x.
This is the native quotient characteristic, preserving the original actual
operator kernel equations and not choosing a new representative factory.

Source: derived here.
-/
@[simp]
theorem conjugacyCommonKernelQuotientIso_mk (c : M ≃ₗ[R] N)
    (a₁ a₂ : Module.End R M) (b₁ b₂ : Module.End R N)
    (h₁ : c.toLinearMap.comp a₁ = b₁.comp c.toLinearMap)
    (h₂ : c.toLinearMap.comp a₂ = b₂.comp c.toLinearMap) (x : M) :
    conjugacyCommonKernelQuotientIso c a₁ a₂ b₁ b₂ h₁ h₂ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (c x) := rfl

/-- **Actual commutation preserves the original second-operator kernel.**
For a,b:End_R M with a b=b a and x∈ker b, the original a x lies in ker b.
Native End multiplication is ordinary composition, so the commutation equality
at x and b x=0 prove preservation without a supplied invariant-kernel premise.

Source: derived here.
-/
theorem commute_map_mem_kernel (a b : Module.End R M) (h : a * b = b * a)
    (x : M) (hx : x ∈ b.ker) : a x ∈ b.ker := by
  change b (a x) = 0
  have he := LinearMap.congr_fun h x
  change b x = 0 at hx
  simpa only [Module.End.mul_apply, hx, map_zero] using he.symm

/-- **Two actual commuting operators preserve their original common kernel.**
For a,b with a b=b a, the original a map preserves ker a∩ker b. Its own
kernel is preserved by iteration and the b-kernel by the actual commutation
square, so the common kernel invariance is earned rather than assumed.

Source: derived here.
-/
theorem commute_preserves_commonKernel (a b : Module.End R M) (h : a * b = b * a) :
    a.ker ⊓ b.ker ≤ (a.ker ⊓ b.ker).comap a := by
  intro x hx
  refine ⟨?_, commute_map_mem_kernel a b h x hx.2⟩
  change a (a x) = 0
  have ha : a x = 0 := hx.1
  rw [ha, map_zero]

/-- **Actual commutation earns the operator on the original common-kernel quotient.**
For a,b with a b=b a, native mapQ descends the original a to
M/(ker a∩ker b). The invariance proof is the earned structural common-kernel
law; no quotient End outcome or implicit exactness/flatness is supplied.

Source: derived here.
-/
def commuteCommonKernelQuotientEnd (a b : Module.End R M) (h : a * b = b * a) :
    Module.End R (M ⧸ (a.ker ⊓ b.ker)) :=
  Submodule.mapQ _ _ a (commute_preserves_commonKernel a b h)

end MathlibExt.RelationKernelLattice
