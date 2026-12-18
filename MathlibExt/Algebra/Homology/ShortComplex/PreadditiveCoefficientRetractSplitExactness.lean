/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreadditiveCoefficientRetractSequenceSourceCoherence

/-!
# Particular split exactness and kernel preservation descend through coefficient retracts

An actual functor retract E→F→E and coherent splitting of the F-mapped
original sequence earn a coherent E-splitting. Its native homology data prove
E's original mapped sequence exact and make its first/last arrows actual
kernel/cokernel cones. This is a particular-sequence result for general
preadditive categories, without assumed global exactness of E or F, or a
desired E-sequence splitting/vanishing outcome.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uI vI uC vC uD vD

variable {I : Type uI} [Category.{vI} I]
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (L : I ⥤ ShortComplex C) (E F : C ⥤ D) [E.Additive] [F.Additive]
  (i : E ⟶ F) (r : F ⟶ E) (hir : i ≫ r = 𝟙 E)
  (σ : PreadditiveSequenceNaturalSplitting (L ⋙ F.mapShortComplex))

include hir σ

/-- **The actual coefficient-functor retract earns exactness of the E-mapped original sequence.**
For X, the descended original coherent maps give a native Splitting of
L(X).map E. Its actual native homology data prove exactness. This does not
assume E or F exact, preserve unrelated kernels, or supply a desired
E-sequence splitting or homology-vanishing result as a field.

Source: derived here.
-/
theorem coefficientRetractSequence_exact (X : I) : ((L.obj X).map E).Exact :=
  ((coefficientRetractSequenceSplitting L E F i r hir σ).splitting X).exact

/-- **The descended original first arrow is an actual kernel of the E-mapped last arrow.**
For X, the native original E-splitting earned from i,r,σ gives a limit
kernel fork with arrow E(f) over E(g). Its original zero equation is
mapped by E, so this particular kernel cone is earned without a general
coefficient kernel-preservation or expected comparison-isomorphism premise.

Source: derived here.
-/
def coefficientRetractSequence_fIsKernel (X : I) :
    IsLimit (KernelFork.ofι (E.map (L.obj X).f)
      (by rw [← E.map_comp, (L.obj X).zero, E.map_zero])) :=
  ((coefficientRetractSequenceSplitting L E F i r hir σ).splitting X).fIsKernel

/-- **The descended original last arrow is an actual cokernel of the E-mapped first arrow.**
For X, native descended splitting provides the colimit cofork E(g) over
E(f). This retains actual original coefficient maps and the original sequence
zero relation, without asserting E preserves all cokernels or assuming a
mapped sequence model/splitting outcome.

Source: derived here.
-/
def coefficientRetractSequence_gIsCokernel (X : I) :
    IsColimit (CokernelCofork.ofπ (E.map (L.obj X).g)
      (by rw [← E.map_comp, (L.obj X).zero, E.map_zero])) :=
  ((coefficientRetractSequenceSplitting L E F i r hir σ).splitting X).gIsCokernel

/-- **The actual mapped sequence becomes short exact when D is abelian.**
For X, native descended Splitting makes the first arrow split mono, last
arrow split epi and sequence exact. In an abelian D these original properties
are native ShortExact of L(X).map E, without global exactness/faithfulness of
either coefficient functor or a desired extension outcome premise.

Source: derived here.
-/
theorem coefficientRetractSequence_shortExact [Abelian D] (X : I) :
    ((L.obj X).map E).ShortExact := by
  let τ := (coefficientRetractSequenceSplitting L E F i r hir σ).splitting X
  exact ⟨τ.exact, τ.mono_f, τ.epi_g⟩

end CategoryTheory.ShortComplex
