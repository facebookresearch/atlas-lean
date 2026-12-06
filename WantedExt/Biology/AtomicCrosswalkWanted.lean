/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Rel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Crosswalks on atomic reporting categories -/

@[expose] public section

namespace WantedExt.Biology.AtomicCrosswalkWanted

open scoped BigOperators

open Classical in
/-- Aggregate natural-number counts over the fibers of a map of reporting atoms. -/
noncomputable def coarseHistogram {I K : Type*} [Fintype I]
    (f : I → K) (n : I → ℕ) (k : K) : ℕ :=
  ∑ i : I with f i = k, n i

open Classical in
/-- Let `I` and `K` be the finite atomic reporting categories of two fixed releases.
An eligible episode contributes to exactly one old atom, so `n : I → ℕ` records disjoint
whole-count bins. The scoped relation `M : SetRel I K` gives an unambiguous allocation
precisely when each old atom has exactly one related new atom. The allocation is the
unique function `f` whose graph is `M`; its coarse histogram sums the old counts over
each target's fiber. Neither injectivity, surjectivity nor nonempty category types are required.
Mapping pairs do not assert category identity or clinical equivalence; the unique-target
condition is an additional requirement of this counting model, not a SKOS axiom.

Sources: E. Lehman, F. T. Leighton and A. R. Meyer, *Mathematics for Computer Science*,
Fall 2010, §7.2.1,
https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-fall-2010/93cad640cf3ed0b23ef70688f452d4d5_MIT6_042JF10_notes.pdf;
§11.2.3, Rule 11.2.2 (The Sum Rule),
https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-fall-2010/fd14182dfb1a679eda5cbd38c48c8bb5_MIT6_042JF10_chap11.pdf;
W3C, *SKOS Reference*, Recommendation of 18 August 2009, §10, especially §10.6.8,
https://www.w3.org/TR/2009/REC-skos-reference-20090818/#mapping. -/
public theorem_wanted atomicCrosswalk
    {I K : Type*} [Fintype I] [Finite K] (M : SetRel I K) :
    (∃! f : I → K, Function.graph f = M) ↔
      ∀ i : I, ∃! k : K, (i, k) ∈ M

end WantedExt.Biology.AtomicCrosswalkWanted
