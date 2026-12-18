/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceCoefficientIsomorphisms
public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceCoefficientConnectingMaps

/-!
# Boundary and splitting reflection under actual original coefficient isomorphisms

An actual natural isomorphism of original sequence functors whose two directions
preserve the actual submodules gives a native quotient row isomorphism. Its
native singleδ square and first/third endpoint isomorphisms reflect zero and
nonzero boundaries and actual Splitting. The hypotheses specify the original
coefficient maps and containments, rather than a desired quotient isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uR v t

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Ring R]
  [HasDerivedCategory.{t} (ModuleCat.{v} R)]
  {L L' : C ⥤ ShortComplex (ModuleCat.{v} R)}
  (K : CompatibleSequenceSubmodules L) (K' : CompatibleSequenceSubmodules L')
  (hL : ∀ X, (L.obj X).ShortExact) (hL' : ∀ X, (L'.obj X).ShortExact)
  (hp : ∀ X, (K.K₂ X).comap (L.obj X).f.hom = K.K₁ X)
  (hi : ∀ X, (K.K₂ X).map (L.obj X).g.hom = K.K₃ X)
  (hp' : ∀ X, (K'.K₂ X).comap (L'.obj X).f.hom = K'.K₁ X)
  (hi' : ∀ X, (K'.K₂ X).map (L'.obj X).g.hom = K'.K₃ X)
  (e : L ≅ L')
  (h₁ : ∀ X, K.K₁ X ≤ (K'.K₁ X).comap (e.hom.app X).τ₁.hom)
  (h₂ : ∀ X, K.K₂ X ≤ (K'.K₂ X).comap (e.hom.app X).τ₂.hom)
  (h₃ : ∀ X, K.K₃ X ≤ (K'.K₃ X).comap (e.hom.app X).τ₃.hom)
  (g₁ : ∀ X, K'.K₁ X ≤ (K.K₁ X).comap (e.inv.app X).τ₁.hom)
  (g₂ : ∀ X, K'.K₂ X ≤ (K.K₂ X).comap (e.inv.app X).τ₂.hom)
  (g₃ : ∀ X, K'.K₃ X ≤ (K.K₃ X).comap (e.inv.app X).τ₃.hom)

/-- **An actual two-sided coefficient isomorphism reflects the original quotient boundary.**
For original X, e and the six actual containments earn a quotient row
isomorphism. Its first and third components remain isomorphisms under native
singleFunctor and shift. Cancel those actual components in native δ naturality:
the original quotient boundary is zero iff the target original boundary is zero.

Source: derived here.
-/
theorem compatibleQuotientCoefficient_singleDelta_zero_iff (X : C) :
    (K.quotientRowFunctor_shortExact hL hp hi X).singleδ = 0 ↔
      (K'.quotientRowFunctor_shortExact hL' hp' hi' X).singleδ = 0 := by
  let q := (compatibleQuotientCoefficientNatIso K K' e h₁ h₂ h₃ g₁ g₂ g₃).app X
  have hn : (K.quotientRowFunctor_shortExact hL hp hi X).singleδ ≫
      ((singleFunctor (ModuleCat.{v} R) 0).map q.hom.τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map q.hom.τ₃ ≫
        (K'.quotientRowFunctor_shortExact hL' hp' hi' X).singleδ :=
    ((K.quotientRowFunctor_shortExact hL hp hi X).singleTriangle.map
      (K'.quotientRowFunctor_shortExact hL' hp' hi' X) q.hom).comm₃.symm
  constructor
  · intro hz
    apply (comp_eq_zero_iff_of_epi
      ((singleFunctor (ModuleCat.{v} R) 0).map q.hom.τ₃)).mp
    rw [← hn, hz, zero_comp]
  · intro hz
    apply (comp_eq_zero_iff_of_mono
      (((singleFunctor (ModuleCat.{v} R) 0).map q.hom.τ₁)⟦(1 : ℤ)⟧')).mp
    rw [hn, hz, comp_zero]

/-- **The same actual coefficient isomorphism reflects genuine quotient splittings.**
For original X and the actual e,K,K', the preceding boundary zero equivalence
and native singleδ zero/splitting characteristic identify Nonempty Splitting
of the two original quotient rows. No quotient splitting or target-model
isomorphism is supplied as a premise; both rows are earned from structural data.

Source: derived here.
-/
theorem compatibleQuotientCoefficient_splitting_iff (X : C) :
    Nonempty (K.quotientRowFunctor.obj X).Splitting ↔
      Nonempty (K'.quotientRowFunctor.obj X).Splitting := by
  rw [← K.quotientRowFunctor_singleDelta_zero_iff_splitting hL hp hi X,
    ← K'.quotientRowFunctor_singleDelta_zero_iff_splitting hL' hp' hi' X]
  exact compatibleQuotientCoefficient_singleDelta_zero_iff
    K K' hL hL' hp hi hp' hi' e h₁ h₂ h₃ g₁ g₂ g₃ X

/-- **A nonzero original quotient boundary survives an actual coefficient isomorphism.**
For original X and the two-sided compatible e, zero reflection gives nonzero
reflection by contraposition in both directions. This detects actual nonsplit
quotient extensions independently of coefficient chart choices, retaining the
original boundary, original submodules and positive native shift.

Source: derived here.
-/
theorem compatibleQuotientCoefficient_singleDelta_ne_zero_iff (X : C) :
    (K.quotientRowFunctor_shortExact hL hp hi X).singleδ ≠ 0 ↔
      (K'.quotientRowFunctor_shortExact hL' hp' hi' X).singleδ ≠ 0 :=
  not_congr (compatibleQuotientCoefficient_singleDelta_zero_iff
    K K' hL hL' hp hi hp' hi' e h₁ h₂ h₃ g₁ g₂ g₃ X)

end CategoryTheory.ShortComplex
