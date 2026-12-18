/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceReindexedExactnessDelta
public import Mathlib.CategoryTheory.EpiMono

/-!
# Native connecting-map reflection from actual split endpoint components

For a morphism of genuine original module short exact rows, a split first
component remains split under the native single functor and shift. A zero
target boundary therefore forces the original source boundary to vanish.
Dually, a split third component descends source zero to target zero. These
conditions concern actual original maps, not an expected sequence isomorphism.
No preservation of arbitrary module monomorphisms or epimorphisms by the
derived single functor is asserted: split maps are absolute and suffice here.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uR v t

variable {R : Type uR} [Ring R]
  [HasDerivedCategory.{t} (ModuleCat.{v} R)]
  {S T : ShortComplex (ModuleCat.{v} R)}
  (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T)

/-- **A split original first component reflects zero of the native target boundary.**
For genuine hS,hT and the actual row map φ, let r₁ retract φ₁. Native
singleFunctor followed by shift carries that split mono to a mono. The
native third square δS;single(φ₁)[1]=single(φ₃);δT therefore reflects
δT=0 to δS=0. No full row isomorphism or derived arbitrary-mono preservation is needed.

Source: derived here.
-/
theorem singleDelta_eq_zero_of_split_first (s : SplitMono φ.τ₁)
    (hz : hT.singleδ = 0) : hS.singleδ = 0 := by
  letI : IsSplitMono φ.τ₁ := IsSplitMono.mk' s
  have hn := (hS.singleTriangle.map hT φ).comm₃.symm
  apply (comp_eq_zero_iff_of_mono
    (((singleFunctor (ModuleCat.{v} R) 0).map φ.τ₁)⟦(1 : ℤ)⟧')).mp
  rw [hn, hz, comp_zero]

/-- **A split original third component descends zero of the native source boundary.**
For genuine hS,hT, let i₃ section φ₃. The actual split epi is preserved
by native singleFunctor, so its precomposition is epi. Native δ naturality
and cancellation descend δS=0 to δT=0, retaining both original row objects
and positive shift without an expected connecting-map or exact-functor premise.

Source: derived here.
-/
theorem singleDelta_eq_zero_of_split_third (s : SplitEpi φ.τ₃)
    (hz : hS.singleδ = 0) : hT.singleδ = 0 := by
  letI : IsSplitEpi φ.τ₃ := IsSplitEpi.mk' s
  have hn := (hS.singleTriangle.map hT φ).comm₃.symm
  apply (comp_eq_zero_iff_of_epi
    ((singleFunctor (ModuleCat.{v} R) 0).map φ.τ₃)).mp
  rw [← hn, hz, zero_comp]

/-- **Split first and third components reflect vanishing without a whole-row isomorphism.**
For φ with an actual first retraction and actual third section, apply the
two native cancellation directions. Then δS=0 iff δT=0 even when φ₂
is not invertible. These are structural split-map hypotheses; no row-isomorphism
or desired boundary equivalence is supplied as data.

Source: derived here.
-/
theorem singleDelta_zero_iff_split_endpoints
    (s₁ : SplitMono φ.τ₁) (s₃ : SplitEpi φ.τ₃) :
    hS.singleδ = 0 ↔ hT.singleδ = 0 :=
  ⟨singleDelta_eq_zero_of_split_third hS hT φ s₃,
    singleDelta_eq_zero_of_split_first hS hT φ s₁⟩

/-- **A nonzero source boundary forces target nonzero under an actual first retraction.**
For hS,hT,φ and an actual split mono first component, target zero would
reflect source zero by native singleδ cancellation. Thus any actual nonzero
source boundary survives this coefficient map, with no assumption on the
middle component or general module-mono preservation in the derived category.

Source: derived here.
-/
theorem singleDelta_ne_zero_of_split_first (s : SplitMono φ.τ₁)
    (hz : hS.singleδ ≠ 0) : hT.singleδ ≠ 0 :=
  fun h => hz (singleDelta_eq_zero_of_split_first hS hT φ s h)

/-- **A nonzero target boundary forces source nonzero under an actual third section.**
For hS,hT,φ and an actual split epi third component, source zero would
descend to target zero. Hence nonzero target δ detects nonzero source δ
through the actual original map, without asserting target singleFunctor preserves
all module epimorphisms or inventing a comparison-model isomorphism.

Source: derived here.
-/
theorem singleDelta_ne_zero_of_split_third (s : SplitEpi φ.τ₃)
    (hz : hT.singleδ ≠ 0) : hS.singleδ ≠ 0 :=
  fun h => hz (singleDelta_eq_zero_of_split_third hS hT φ s h)

end CategoryTheory.ShortComplex
