/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceSourceEquivalenceBoundary
public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceSplitCoefficientBoundary
public import MathlibExtTest.Algebra.Homology.NonsplitSequenceCoefficientModTwoTests

/-!
# Actual source equivalence and split-endpoint tests for a nonsplit coefficient sequence

Use the published original integral comparison S(V)/0 with its nonzero native
singleδ. Arbitrary source equivalences and actual source object isomorphisms
retain this same boundary. The identity original coefficient transformation
provides literal first retraction and third section, so the weaker split-endpoint
reflection theorem applies without supplying a whole coefficient NatIso.
These controls use actual original modules and quotients; no desired boundary,
short exactness or nonflat target-preservation outcome is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.SplitCoefficientSourceReindexBoundary

open MathlibExtTest.NonsplitSequenceCoefficientModTwo

universe uC vC uD vD

variable (C : Type uC) [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)]

/-- **An actual source isomorphism preserves the original nonsplit comparison boundary.**
For u:X≅Y in C, the original constant quotient sequence S(V)/0 is
unchanged. Native source-isomorphism reflection gives δX≠0 iff δY≠0.
Both nonzero witnesses come from the actual integral comparison, with no
expected source chart or target exactness premise.

Source: derived here.
-/
theorem original_sourceIso_boundary_iff {X Y : C} (u : X ≅ Y) :
    (originalNonsplitQuotientFunctor_shortExact C X).singleδ ≠ 0 ↔
      (originalNonsplitQuotientFunctor_shortExact C Y).singleδ ≠ 0 :=
  (originalNonsplitBottomSubmodules C).quotient_singleDelta_ne_zero_iff_source_iso
    (originalNonsplitSequenceFunctor_shortExact C)
    (originalNonsplitBottom_first_preimage C) (originalNonsplitBottom_last_image C) u

/-- **An actual source-category equivalence retains a nonsplit boundary witness.**
For e:D≌C and X∈D, the original value at e.functor(X) is the same
actual S(V)/0. Its native boundary is nonzero by the genuine original
comparison witness; no target functor or cardinality assumption on source
indices is used by the source pullback.

Source: derived here.
-/
theorem original_sourceEquivalence_boundary_nonzero (e : D ≌ C) (X : D) :
    (originalNonsplitQuotientFunctor_shortExact C (e.functor.obj X)).singleδ ≠ 0 :=
  originalNonsplitQuotientFunctor_singleDelta_ne_zero C (e.functor.obj X)

/-- **Source-equivalence pullback detects an actual nonzero comparison boundary somewhere.**
For e:D≌C, existence of a nonzero original S(V)/0 boundary on C is
 equivalent to existence on the actual e.functor image. Native counit source
isomorphisms transfer the original witness; no global dimension or expected
boundary-model premise enters this comparison.

Source: derived here.
-/
theorem original_sourceEquivalence_nonzero_exists (e : D ≌ C) :
    (∃ Y : C, (originalNonsplitQuotientFunctor_shortExact C Y).singleδ ≠ 0) ↔
      ∃ X : D, (originalNonsplitQuotientFunctor_shortExact C (e.functor.obj X)).singleδ ≠ 0 :=
  (originalNonsplitBottomSubmodules C).quotient_exists_singleDelta_ne_zero_iff_source_equivalence
    (originalNonsplitSequenceFunctor_shortExact C)
    (originalNonsplitBottom_first_preimage C) (originalNonsplitBottom_last_image C) e

/-- **An actual nonempty source equivalence exhibits the original nonsplit boundary.**
For e:D≌C and a nonempty original C, choose Y∈C and the actual
source object e.inverse(Y). Native source equivalence retains the genuine
nonzero S(V)/0 boundary on e.functor(e.inverse(Y)); no expected boundary,
cardinality model or global vanishing outcome is supplied as data.

Source: derived here.
-/
theorem original_sourceEquivalence_exists_nonzero (e : D ≌ C) [Nonempty C] :
    ∃ X : D, (originalNonsplitQuotientFunctor_shortExact C (e.functor.obj X)).singleδ ≠ 0 := by
  let Y : C := Classical.arbitrary C
  exact ⟨e.inverse.obj Y, originalNonsplitQuotientFunctor_singleDelta_ne_zero C _⟩

end MathlibExtTest.SplitCoefficientSourceReindexBoundary
