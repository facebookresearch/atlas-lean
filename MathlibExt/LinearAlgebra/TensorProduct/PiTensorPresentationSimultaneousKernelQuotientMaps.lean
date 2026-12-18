/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.LinearAlgebra.TensorProduct.PiTensorPresentationSimultaneousKernelNaturality

/-!
# Actual tensor presentation maps on simultaneous-kernel quotient layers

The existing tensorPresentationMap preserves the actual simultaneous kernel
when every original component coefficient square holds. Native mapQ descends
that same original map to the quotient layers. Original tensor quotient values
and actual bijective reindexing are retained; no kernel quotient is moved through
tensoring and no coefficient flatness or target model is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExt.PiRelationReindex

open FiniteRelationCoefficient PiRelationCoefficient ProductRelationCoefficient

universe uR uI uK uJ vM vP vQ vN vL

variable {R : Type uR} [CommRing R] {I : Type uI} {K : Type uK} {J : Type uJ}
  {M : Type vM} [AddCommGroup M] [Module R M]
  {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  {Q : I → Type vQ} [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
  {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  {L : I → Type vL} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]

/-- **The original tensor presentation map descends through its actual simultaneous kernel.**
For A,B,f,g,h and xⱼ,yⱼ with all actual coefficient squares hg, the
existing tensorPresentationMap preserves the original simultaneous kernel.
Native mapQ therefore gives the original tensor quotient layer map; no
supplied comparison or kernel/tensor interchange is needed.

Source: derived here.
-/
def piTensorPresentationSimultaneousKernelQuotientMap
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i)) :
    (((M ⊗[R] (∀ i, N i)) ⧸ TensorCoefficientQuotient.coefficientRange M
      (LinearMap.range (LinearMap.piMap A))) ⧸
        (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker)) →ₗ[R]
      (((M ⊗[R] (∀ i, L i)) ⧸ TensorCoefficientQuotient.coefficientRange M
        (LinearMap.range (LinearMap.piMap B))) ⧸
          (⨅ j, (tensorRelationEnd M (piRelationPair B (y j))).ker)) :=
  Submodule.mapQ _ _
    (tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
      (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h))
    (piTensorPresentationMap_mem_simultaneousKernel A B f g h x y hg)

/-- **The actual tensor quotient-layer map keeps the original quotient representative.**
For q in the original coefficient-range quotient, its class modulo the actual
simultaneous kernel maps to the class of tensorPresentationMap(q). Both
quotient relations and the fixed tensor coefficient M are the original ones.

Source: derived here.
-/
@[simp]
theorem piTensorPresentationSimultaneousKernelQuotientMap_mk
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i))
    (q : (M ⊗[R] (∀ i, N i)) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range (LinearMap.piMap A))) :
    piTensorPresentationSimultaneousKernelQuotientMap (M := M) A B f g h x y hg
        (Submodule.Quotient.mk q) =
      Submodule.Quotient.mk
        (tensorPresentationMap M (LinearMap.piMap A) (LinearMap.piMap B)
          (LinearMap.piMap f) (LinearMap.piMap g) (piPresentation_square A B f g h) q) := rfl

/-- **Actual tensor presentation quotient layers commute with original bijective reindexing.**
For e:K≃I and the same original h,hg, compose the two actual layer maps
with the earned simultaneous-kernel quotient isomorphisms. On each original
representative the statement is the existing tensor presentation square, so
native quotient extensionality gives the equality without flatness or exactness.

Source: derived here.
-/
theorem piTensorPresentationSimultaneousKernelQuotientMap_reindex_naturality (e : K ≃ I)
    (A : ∀ i, P i →ₗ[R] N i) (B : ∀ i, Q i →ₗ[R] L i)
    (f : ∀ i, P i →ₗ[R] Q i) (g : ∀ i, N i →ₗ[R] L i)
    (h : ∀ i, (g i).comp (A i) = (B i).comp (f i))
    (x : J → ∀ i, relationEndPairs (A i)) (y : J → ∀ i, relationEndPairs (B i))
    (hg : ∀ j i, (g i).comp (coefficientEnd (x j i)) =
      (coefficientEnd (y j i)).comp (g i)) :
    (piReindexTensorSimultaneousKernelQuotientIso (M := M) e B y).toLinearMap.comp
        (piTensorPresentationSimultaneousKernelQuotientMap (M := M) A B f g h x y hg) =
      (piTensorPresentationSimultaneousKernelQuotientMap (M := M)
        (fun k => A (e k)) (fun k => B (e k)) (fun k => f (e k)) (fun k => g (e k))
        (fun k => h (e k)) (fun j k => x j (e k)) (fun j k => y j (e k))
        (fun j k => hg j (e k))).comp
          (piReindexTensorSimultaneousKernelQuotientIso (M := M) e A x).toLinearMap := by
  apply LinearMap.ext
  intro q
  obtain ⟨z, rfl⟩ := (⨅ j, (tensorRelationEnd M (piRelationPair A (x j))).ker).mkQ_surjective q
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    piReindexTensorSimultaneousKernelQuotientIso_mk,
    piTensorPresentationSimultaneousKernelQuotientMap_mk]
  exact congrArg Submodule.Quotient.mk
    (LinearMap.congr_fun (piReindexTensorQuotientIso_naturality (M := M) e A B f g h) z)

end MathlibExt.PiRelationReindex
