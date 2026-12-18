/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreadditiveSequenceSplittingProjectors
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Additive coefficient transport preserves the actual kernels of split sequences

An actual split original sequence supplies its own kernel fork f of g and
cokernel cofork g of f. Every additive target functor maps the original splitting
and therefore maps these particular cones to limit/colimit cones. This earns
preservation of the actual kernels/cokernels involved, even for a nonexact
coefficient functor, without claiming arbitrary-kernel preservation. The source
coherent maps retain original worlds and provide these limits at every index.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.PreadditiveSequenceNaturalSplitting

universe uI vI uC vC uD vD

variable {I : Type uI} [Category.{vI} I]
  {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {L : I ⥤ ShortComplex C} (σ : PreadditiveSequenceNaturalSplitting L)
  (E : C ⥤ D) [E.Additive]

include σ

/-- **The actual original split sequence remains exact under an arbitrary additive coefficient.**
For X∈I, native Splitting.map E gives the actual mapped r,s and its
three equations. Native splitting homology data then prove (L(X).map E).Exact.
This concerns the original split sequence and assumes no exactness or arbitrary
kernel preservation of E.

Source: derived here.
-/
theorem mapCoefficient_exact (X : I) : ((L.obj X).map E).Exact :=
  ((σ.splitting X).map E).exact

/-- **The actual mapped first arrow is the kernel of the mapped original last arrow.**
For X, native Splitting.map E provides the actual split sequence in D.
Its first map E(f) is the limit kernel fork of E(g), using the original
mapped zero equation. No kernel-model isomorphism or preservation of unrelated
morphisms is supplied as an input.

Source: derived here.
-/
def mapCoefficient_fIsKernel (X : I) :
    IsLimit (KernelFork.ofι (E.map (L.obj X).f)
      (by rw [← E.map_comp, (L.obj X).zero, E.map_zero])) :=
  ((σ.splitting X).map E).fIsKernel

/-- **The actual mapped last arrow is the cokernel of the mapped original first arrow.**
For X, native coefficient transport of the original split maps earns the
colimit cofork E(g) of E(f). The original diagram and maps are retained,
and no arbitrary-cokernel or full-exact-functor premise is assumed.

Source: derived here.
-/
def mapCoefficient_gIsCokernel (X : I) :
    IsColimit (CokernelCofork.ofπ (E.map (L.obj X).g)
      (by rw [← E.map_comp, (L.obj X).zero, E.map_zero])) :=
  ((σ.splitting X).map E).gIsCokernel

/-- **An additive coefficient functor preserves the actual original kernel diagram of g.**
For X, the original splitting makes f the kernel of g, and the mapped
splitting makes E(f) the kernel of E(g). The native cone equivalence earns
PreservesLimit(parallelPair(g,0)) E for this particular original arrow; it says
nothing about unrelated kernels or a nonflat coefficient functor being left exact.

Source: derived here.
-/
theorem preservesOriginalSplitKernel (X : I) :
    PreservesLimit (parallelPair (L.obj X).g 0) E := by
  apply preservesLimit_of_preserves_limit_cone (σ.splitting X).fIsKernel
  exact (KernelFork.isLimitMapConeEquiv (KernelFork.ofι (L.obj X).f (L.obj X).zero) E).symm
    (σ.mapCoefficient_fIsKernel E X)

/-- **An additive coefficient functor preserves the actual original cokernel diagram of f.**
For X, original g is the cokernel of f by the actual splitting, and E(g)
is the cokernel of E(f) by native mapped splitting. The native cofork
comparison earns preservation of this particular cokernel; no exactness of E
or expected general coefficient-model isomorphism is assumed.

Source: derived here.
-/
theorem preservesOriginalSplitCokernel (X : I) :
    PreservesColimit (parallelPair (L.obj X).f 0) E := by
  apply preservesColimit_of_preserves_colimit_cocone (σ.splitting X).gIsCokernel
  exact (CokernelCofork.isColimitMapCoconeEquiv
    (CokernelCofork.ofπ (L.obj X).g (L.obj X).zero) E).symm
    (σ.mapCoefficient_gIsCokernel E X)

end CategoryTheory.ShortComplex.PreadditiveSequenceNaturalSplitting
