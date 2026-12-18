/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceReindexedExactnessDelta

/-!
# Actual identity and iterated source-category pullback coherence

For G:E→D,F:D→C, reindex original compatible sequence data along F and
then G. The actual kernel and quotient functor values retain exactly the
original submodules at F(GX), and maps use L.map(F.map(G.map u)). Native
identity components give the comparison with reindexing along G⋙F. These
statements are about source-category composition, independent of target exactness
or preservation of arbitrary operator kernels by a coefficient functor.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.CompatibleSequenceSubmodules

universe uC vC uD vD uE vE uR v

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {E : Type uE} [Category.{vE} E] {R : Type uR} [Ring R]
  {L : C ⥤ ShortComplex (ModuleCat.{v} R)} (K : CompatibleSequenceSubmodules L)

/-- **Identity source pullback gives the original kernel sequence functor.**
For original L,K, the actual identity source functor leaves every module,
submodule and restricted source arrow unchanged. Native identity components
therefore give an isomorphism from the pulled-back kernel functor to the
original one, with no additional exactness or expected kernel transport hypothesis.

Source: derived here.
-/
def reindexIdKernelFunctorIso :
    (K.reindex (𝟭 C)).kernelRowFunctor ≅ K.kernelRowFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y u; simp)

/-- **Identity source pullback gives the original quotient sequence functor.**
For L,K, the original quotient carriers and mapQ arrows are the same
under source identity. Native identity components give the functor isomorphism
without changing original quotient representatives or using a target coefficient
functor whose kernel preservation would need a separate hypothesis.

Source: derived here.
-/
def reindexIdQuotientFunctorIso :
    (K.reindex (𝟭 C)).quotientRowFunctor ≅ K.quotientRowFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y u; simp)

variable (F : D ⥤ C) (G : E ⥤ D)

/-- **Iterated kernel source pullback agrees with the actual composite source functor.**
For G,F and original K, both constructions use Kᵢ(F(GX)) and the
same restricted arrow L.map(F.map(G.map u)). Native identity components
identify the two kernel functors, preserving independent source-category worlds
and using no expected kernel-functor comparison as input.

Source: derived here.
-/
def reindexCompKernelFunctorIso :
    ((K.reindex F).reindex G).kernelRowFunctor ≅ (K.reindex (G ⋙ F)).kernelRowFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y u; simp)

/-- **Iterated quotient source pullback agrees with the actual composite source functor.**
For G,F, both quotient rows at X use the same Kᵢ(F(GX)) relations.
Their native mapQ source arrows are induced by the same original composite
map. Identity components earn the quotient functor comparison without a
chosen quotient isomorphism or target exactness premise.

Source: derived here.
-/
def reindexCompQuotientFunctorIso :
    ((K.reindex F).reindex G).quotientRowFunctor ≅ (K.reindex (G ⋙ F)).quotientRowFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intro X Y u; simp)

/-- **The iterated source comparison keeps original first kernel inclusions unchanged.**
For X∈E, the first component of the iterated kernel comparison is the
actual identity of K₁(F(GX)). Composing it with the original subtype inclusion
recovers that same original inclusion, fixing the normalization of source
coordinates without adding a new kernel chart or factory.

Source: derived here.
-/
theorem reindexCompKernelFunctorIso_first (X : E) :
    ((K.reindexCompKernelFunctorIso F G).hom.app X).τ₁ =
      𝟙 (((K.reindex F).reindex G).kernelRowFunctor.obj X).X₁ := rfl

/-- **The iterated source comparison keeps original quotient classes unchanged.**
For X∈E and original x∈L(F(GX)).X₂, the middle comparison component
sends its original quotient class [x] to [x]. This ties the native source
associativity comparison to actual mapQ representatives, not to an abstract
chosen coordinate model with an assumed identity result.

Source: derived here.
-/
theorem reindexCompQuotientFunctorIso_middle_mk (X : E)
    (x : (L.obj (F.obj (G.obj X))).X₂) :
    ((K.reindexCompQuotientFunctorIso F G).hom.app X).τ₂
        (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

end CategoryTheory.ShortComplex.CompatibleSequenceSubmodules
