/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceSourceCoefficientDeltaExchange
public import MathlibExtTest.Algebra.Homology.NonsplitOperatorQuotientRowModTwoTests
public import Mathlib.CategoryTheory.Functor.Const

/-!
# An actual nonsplit coefficient sequence functor and a genuine Mod2 obstruction

For an arbitrary source C, use the actual integral matrix comparison
V=v* on H=Homℤ(M₂(ℤ)×M₂(ℤ),M₂(ℤ)), with v(x,y)=(x,4y), and
its native range/cokernel SES. The constant sequence functor has bottom
compatible submodules, whose structural preimage/image conditions are earned
from original injectivity and native bottom image. Its quotient functor retains
a nonzero original native singleδ. This actual nonsplitting coexists with the
nonzero pure tensor [1⊗1] killed by ×2 after coefficient tensoring with ZMod2;
no exactness or boundary transport through that nonflat operation is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open scoped TensorProduct

namespace MathlibExtTest.NonsplitSequenceCoefficientModTwo

open MathlibExtTest.NonsplitOperatorQuotientRow
open MathlibExtTest.NonflatCoefficientFamilyLayer

universe uC vC

variable (C : Type uC) [Category.{vC} C]

/-- **The original integral comparison range/cokernel SES gives a constant sequence functor.**
For C arbitrary, L(X)=S(V) with original endpoints im(V),H,coker(V),
and all original source maps are the native identity row map. The actual
comparison V and its nonsplit short exactness remain the same published ones.

Source: derived here.
-/
abbrev originalNonsplitSequenceFunctor : C ⥤ ShortComplex (ModuleCat.{0} ℤ) :=
  (Functor.const C).obj S

/-- **Original bottom submodules form structural compatible-submodule functor data.**
For L above, all three Kᵢ(X)=0. Every original row or source map sends
zero to zero, so the six native containments hold without an assumed
quotient exactness, connecting map or desired functorial splitting field.

Source: derived here.
-/
def originalNonsplitBottomSubmodules :
    CompatibleSequenceSubmodules (originalNonsplitSequenceFunctor C) where
  K₁ := fun _ => ⊥
  K₂ := fun _ => ⊥
  K₃ := fun _ => ⊥
  row_f := fun _ => bot_le
  row_g := fun _ => bot_le
  map₁ := fun _ => bot_le
  map₂ := fun _ => bot_le
  map₃ := fun _ => bot_le

/-- **Every original constant comparison row is genuinely short exact.**
For X∈C, the actual native range/cokernel sequence of V has its existing
moduleRangeCokernelSequence_shortExact witness. The original matrix comparison
and preferred coker(V) endpoint are preserved; this says nothing about a tensor image.

Source: derived here.
-/
theorem originalNonsplitSequenceFunctor_shortExact (X : C) :
    ((originalNonsplitSequenceFunctor C).obj X).ShortExact := hS

/-- **The original first injection earns the bottom preimage condition functorially.**
For X∈C, preimage of the middle bottom under original f is ker(f)=0.
The existing actual comparison injection gives this native submodule equality;
no expected quotient SES is inserted into the structural data.

Source: derived here.
-/
theorem originalNonsplitBottom_first_preimage (X : C) :
    ((originalNonsplitBottomSubmodules C).K₂ X).comap
        ((originalNonsplitSequenceFunctor C).obj X).f.hom =
      (originalNonsplitBottomSubmodules C).K₁ X := zero_row_first_preimage

/-- **Native bottom image gives the original final structural condition at every source.**
For X∈C, image of K₂(X)=0 under the actual original g is K₃(X)=0.
The same preferred original quotient endpoints are retained; no coefficient
exactness, quotient chart or expected boundary is assumed.

Source: derived here.
-/
theorem originalNonsplitBottom_last_image (X : C) :
    ((originalNonsplitBottomSubmodules C).K₂ X).map
        ((originalNonsplitSequenceFunctor C).obj X).g.hom =
      (originalNonsplitBottomSubmodules C).K₃ X := zero_row_last_image

/-- **The generic bottom quotient sequence functor has genuine original SES values.**
For X∈C, the actual original short exactness and bottom preimage/image
equalities earn the generic quotientRowFunctor(X).ShortExact. Its maps are
native original mapQ and its carriers are Sᵢ(V)/0, with no replacement sequence.

Source: derived here.
-/
theorem originalNonsplitQuotientFunctor_shortExact (X : C) :
    ((originalNonsplitBottomSubmodules C).quotientRowFunctor.obj X).ShortExact :=
  (originalNonsplitBottomSubmodules C).quotientRowFunctor_shortExact
    (originalNonsplitSequenceFunctor_shortExact C)
    (originalNonsplitBottom_first_preimage C) (originalNonsplitBottom_last_image C) X

section NativeBoundary

variable [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)]

/-- **The actual original nonsplit boundary remains nonzero in the generic quotient functor.**
For X∈C, the quotient functor value is the same original bottom quotient
S(V)/0. Its native projection first endpoint is an isomorphism, so the
published original nonzero singleδ remains nonzero on this actual functor value.
No expected nonsplitting or comparison isomorphism is introduced as data.

Source: derived here.
-/
theorem originalNonsplitQuotientFunctor_singleDelta_ne_zero (X : C) :
    (originalNonsplitQuotientFunctor_shortExact C X).singleδ ≠ 0 :=
  original_zeroQuotient_singleDelta_nonzero

/-- **Actual source maps preserve the nonzero original coefficient-functor boundary.**
For u:X→Y, the generic quotient source map is the original identity row
map on S(V)/0. Native triangle naturality gives the first/third boundary
square with positive shift +1. Both original nonzero boundaries and quotient
carriers remain unchanged, without a source-index restriction on C.

Source: derived here.
-/
theorem originalNonsplitQuotientFunctor_singleDelta_source {X Y : C} (u : X ⟶ Y) :
    (originalNonsplitQuotientFunctor_shortExact C X).singleδ ≫
        ((singleFunctor (ModuleCat.{0} ℤ) 0).map
          ((originalNonsplitBottomSubmodules C).quotientRowFunctor.map u).τ₁)⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{0} ℤ) 0).map
          ((originalNonsplitBottomSubmodules C).quotientRowFunctor.map u).τ₃ ≫
        (originalNonsplitQuotientFunctor_shortExact C Y).singleδ :=
  (originalNonsplitBottomSubmodules C).quotientRowFunctor_singleDelta_naturality
    (originalNonsplitSequenceFunctor_shortExact C)
    (originalNonsplitBottom_first_preimage C) (originalNonsplitBottom_last_image C) u

/-- **The actual nonzero boundary and a genuine nonflat quotient failure coexist.**
For X∈C, δ of the actual original S(V)/0 functor value is nonzero.
For T=ℤ⊗ℤZMod2 and w=1⊗1, the singleton identity-family quotient [w]
is nonzero but native mapQ(twoMap⊗id) kills it. These are separate actual
facts, preserving nonsplitting and nonflatness without asserting tensor exactness.

Source: derived here.
-/
theorem originalNonsplitBoundary_and_nonflat_original_quotient (X : C) :
    (originalNonsplitQuotientFunctor_shortExact C X).singleδ ≠ 0 ∧
      (Submodule.Quotient.mk w : T ⧸ (⨅ j, (a j).ker)) ≠ 0 ∧
        Submodule.mapQ (⨅ j, (a j).ker) (⨅ j, (a j).ker)
          (TensorProduct.map twoMap (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2))
          tensor_twoMap_kernel_containment (Submodule.Quotient.mk w) = 0 :=
  ⟨originalNonsplitQuotientFunctor_singleDelta_ne_zero C X,
    native_quotient_nonflat_obstruction⟩

end NativeBoundary

end MathlibExtTest.NonsplitSequenceCoefficientModTwo
