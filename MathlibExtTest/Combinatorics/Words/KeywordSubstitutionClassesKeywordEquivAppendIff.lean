/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Words.KeywordSubstitutionClassesKeywordEquivAppendIff
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Basic.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.Combinatorics.Words.KeywordGraphDistance
import MathlibExt.Combinatorics.Words.KeywordGraphSymmetries
import MathlibExt.Combinatorics.Words.KeywordSimpleMapComm
import MathlibExt.NumberTheory.Recurrences.MStepFibonacciPartialSums

namespace MathlibExtTest.Combinatorics.Words.KeywordSubstitutionClassesKeywordEquivAppendIff

open MetaMathlibExt

-- A length-two keyword exchanging its first two letters with their negations.
private abbrev keyword := ![true, false]
private abbrev before := ![true, false, true]
private abbrev after := ![false, true, true]
private abbrev suffix := ![false, true]

-- The first simple map exchanges the keyword with its negation.
private theorem flip_prefix : keywordSimpleMap keyword 0 before = after := by
  have ha : KeywordApplicable keyword 0 before := ⟨by decide, Or.inl (by decide)⟩
  funext j
  rw [keywordSimpleMap_apply_of_applicable keyword 0 before ha]
  revert j
  decide

-- The substitution step as a keyword equivalence.
private theorem step_equiv : KeywordEquiv keyword before after :=
  Relation.ReflTransGen.single ⟨0, flip_prefix⟩

-- The instance is non-degenerate: the step genuinely changes the word.
example : before ≠ after := by decide

-- Appending a fixed suffix preserves the substitution step.
example : KeywordEquiv keyword (Fin.append before suffix) (Fin.append after suffix) :=
  (keywordEquiv_append_iff keyword before after suffix).1.mp step_equiv

-- Prepending a fixed prefix preserves the substitution step.
example : KeywordEquiv keyword (Fin.append suffix before) (Fin.append suffix after) :=
  (keywordEquiv_append_iff keyword before after suffix).2.mp step_equiv

-- The same substitution, replayed directly on the suffixed words.
private theorem flip_suffix_step :
    keywordSimpleMap keyword 0 (Fin.append before suffix) = Fin.append after suffix := by
  have ha : KeywordApplicable keyword 0 (Fin.append before suffix) :=
    ⟨by decide, Or.inl (by decide)⟩
  funext j
  rw [keywordSimpleMap_apply_of_applicable keyword 0 _ ha]
  revert j
  decide

-- The same substitution, replayed directly on the prefixed words at the shifted position.
private theorem flip_prefix_step :
    keywordSimpleMap keyword 2 (Fin.append suffix before) = Fin.append suffix after := by
  have ha : KeywordApplicable keyword 2 (Fin.append suffix before) :=
    ⟨by decide, Or.inl (by decide)⟩
  funext j
  rw [keywordSimpleMap_apply_of_applicable keyword 2 _ ha]
  revert j
  decide

-- A fixed suffix cancels: equivalence of the suffixed words reflects back.
example : KeywordEquiv keyword before after :=
  (keywordEquiv_append_iff keyword before after suffix).1.mpr
    (Relation.ReflTransGen.single ⟨0, flip_suffix_step⟩)

-- A fixed prefix cancels: equivalence of the prefixed words reflects back.
example : KeywordEquiv keyword before after :=
  (keywordEquiv_append_iff keyword before after suffix).2.mpr
    (Relation.ReflTransGen.single ⟨2, flip_prefix_step⟩)

-- A two-step chain whose second substitution sits at a nonzero position.
private abbrev chain_start := ![true, false, true, false]
private abbrev chain_mid := ![false, true, true, false]
private abbrev chain_end := ![false, true, false, true]

-- The first step of the chain, at position zero.
private theorem chain_step1 : keywordSimpleMap keyword 0 chain_start = chain_mid := by
  have ha : KeywordApplicable keyword 0 chain_start := ⟨by decide, Or.inl (by decide)⟩
  funext j
  rw [keywordSimpleMap_apply_of_applicable keyword 0 _ ha]
  revert j
  decide

-- The second step of the chain, at position two.
private theorem chain_step2 : keywordSimpleMap keyword 2 chain_mid = chain_end := by
  have ha : KeywordApplicable keyword 2 chain_mid := ⟨by decide, Or.inl (by decide)⟩
  funext j
  rw [keywordSimpleMap_apply_of_applicable keyword 2 _ ha]
  revert j
  decide

-- Both steps of the chain genuinely change the word.
example : chain_start ≠ chain_mid ∧ chain_mid ≠ chain_end := by decide

-- The two steps compose into a keyword equivalence.
private theorem chain_equiv : KeywordEquiv keyword chain_start chain_end :=
  (Relation.ReflTransGen.single ⟨0, chain_step1⟩).trans
    (Relation.ReflTransGen.single ⟨2, chain_step2⟩)

-- Appending a fixed suffix preserves the two-step chain.
example : KeywordEquiv keyword (Fin.append chain_start suffix)
    (Fin.append chain_end suffix) :=
  (keywordEquiv_append_iff keyword chain_start chain_end suffix).1.mp chain_equiv

end MathlibExtTest.Combinatorics.Words.KeywordSubstitutionClassesKeywordEquivAppendIff
