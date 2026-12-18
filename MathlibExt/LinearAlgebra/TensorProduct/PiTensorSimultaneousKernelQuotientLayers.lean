/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.ConjugacySimultaneousKernelLattice
public import MathlibExt.LinearAlgebra.TensorProduct.PiBijectiveRelationTensorKernelTransport

/-!
# Simultaneous kernels in original tensor relation quotients

Over a commutative ring, the existing tensor quotient reindex isomorphism
intertwines each actual tensor relation action. It therefore transports
intersections of their kernels and powers, and the quotient layers by those
kernels. No flatness is assumed, no kernel is moved through tensoring, and
arbitrary index/operator types do not invoke a tensor/Pi interchange.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient RelationKernelLattice

universe uR uI uK uJ vM vP vN

variable {R : Type uR} [CommRing R] {I : Type uI} {K : Type uK} {J : Type uJ}
  {M : Type vM} [AddCommGroup M] [Module R M]
  {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Actual tensor reindexing transports simultaneous original action kernels exactly.**
For e:K≃I, Aᵢ and arbitrary xⱼᵢ∈relationEndPairs(Aᵢ), the existing
coefficient-range quotient iso cM maps ⋂ⱼker(tensorRelationEnd M Φ(xⱼ))
to the analogous reindexed intersection. The proof uses the actual action
square; I,K,J may be infinite or empty without tensor/Pi interchange.

Source: derived here.
-/
theorem piReindexTensorSimultaneousKernel_image (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker).map
        (piReindexTensorQuotientIso (M := M) e A).toLinearMap =
      ⨅ j, (tensorRelationEnd M
        (piRelationPair (fun k => A (e k)) (fun k => x j (e k)))).ker :=
  conjugacy_simultaneous_kernel_image (piReindexTensorQuotientIso (M := M) e A)
    (fun j => tensorRelationEnd M (piRelationPair A (x j)))
    (fun j => tensorRelationEnd M
      (piRelationPair (fun k => A (e k)) (fun k => x j (e k))))
    (fun j => piReindexTensorQuotientIso_action (M := M) e A (x j))

/-- **The simultaneous original tensor-action kernel has its actual native restriction iso.**
For e,A,x,M, native ofSubmodules restricts the earned tensor quotient iso
to the exact simultaneous-kernel image. The objects are the actual kernels
inside the original coefficient-range quotients, not tensors of old kernels.

Source: derived here.
-/
def piReindexTensorSimultaneousKernelIso (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker) ≃ₗ[R]
      (⨅ j, (tensorRelationEnd M
        (piRelationPair (fun k => A (e k)) (fun k => x j (e k)))).ker) :=
  (piReindexTensorQuotientIso (M := M) e A).ofSubmodules _ _
    (piReindexTensorSimultaneousKernel_image (M := M) e A x)

/-- **The simultaneous tensor-kernel iso retains its original ambient quotient class.**
For q in the original simultaneous kernel, its transported ambient class is
piReindexTensorQuotientIso M e A q. This is the same earned original tensor
quotient map and does not replace the coefficient carrier or pure tensor witness.

Source: derived here.
-/
@[simp]
theorem piReindexTensorSimultaneousKernelIso_value (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i))
    (q : ⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker) :
    (piReindexTensorSimultaneousKernelIso (M := M) e A x q :
      ((M ⊗[R] (∀ k, N (e k))) ⧸ TensorCoefficientQuotient.coefficientRange M
        (LinearMap.range (LinearMap.piMap (fun k => A (e k)))))) =
          piReindexTensorQuotientIso (M := M) e A q :=
  LinearEquiv.ofSubmodules_apply _ _ _

/-- **Arbitrary ordinary power-kernel intersections survive actual tensor quotient reindexing.**
For an exponent family d:J→ℕ and original xⱼᵢ, the existing relation-pair
and tensorEnd power maps identify ⋂ⱼker(Tⱼᵈʲ). Its exact reindex image is
the same reindexed power intersection, with no nilpotence or flatness hypothesis.

Source: derived here.
-/
theorem piReindexTensorSimultaneousPowerKernel_image (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) (d : J → ℕ) :
    (⨅ j, ((tensorRelationEnd M (piRelationPair A (x j))) ^ d j).ker).map
        (piReindexTensorQuotientIso (M := M) e A).toLinearMap =
      ⨅ j, ((tensorRelationEnd M
        (piRelationPair (fun k => A (e k)) (fun k => x j (e k)))) ^ d j).ker := by
  simpa only [piRelationPair_pow, tensorRelationEnd_pow] using
    piReindexTensorSimultaneousKernel_image (M := M) e A (fun j i => x j i ^ d j)

/-- **The quotient by the actual simultaneous tensor kernel has its original reindex iso.**
For e,A,x,M, quotient the actual coefficient-range quotient by ⋂ⱼker(Tⱼ).
Its exact kernel image gives a native quotient equivalence to the reindexed
layer. This does not tensor an earlier kernel quotient or require coefficient flatness.

Source: derived here.
-/
def piReindexTensorSimultaneousKernelQuotientIso (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i)) :
    (((M ⊗[R] (∀ i, N i)) ⧸ TensorCoefficientQuotient.coefficientRange M
      (LinearMap.range (LinearMap.piMap A))) ⧸
        (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker)) ≃ₗ[R]
      (((M ⊗[R] (∀ k, N (e k))) ⧸ TensorCoefficientQuotient.coefficientRange M
        (LinearMap.range (LinearMap.piMap (fun k => A (e k))))) ⧸
          (⨅ j, (tensorRelationEnd M
            (piRelationPair (fun k => A (e k)) (fun k => x j (e k)))).ker)) :=
  Submodule.Quotient.equiv _ _ (piReindexTensorQuotientIso (M := M) e A)
    (piReindexTensorSimultaneousKernel_image (M := M) e A x)

/-- **The native simultaneous tensor quotient layer keeps the original representative.**
For original q in the coefficient-range quotient, the class of q in the new
kernel quotient maps to the class of its actual reindexed q. Every quotient
and coefficient action is the same original one used before this extra layer.

Source: derived here.
-/
@[simp]
theorem piReindexTensorSimultaneousKernelQuotientIso_mk (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (x : J → ∀ i, relationEndPairs (A i))
    (q : (M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) :
    piReindexTensorSimultaneousKernelQuotientIso (M := M) e A x (Submodule.Quotient.mk q) =
      Submodule.Quotient.mk (piReindexTensorQuotientIso (M := M) e A q) := rfl

end MathlibExt.PiRelationReindex
