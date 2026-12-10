/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.SetTheory.Cardinal.LargeCardinal.Measurable
public import MathlibExt.SetTheory.Ultrafilter.Normal
public import Mathlib.SetTheory.Ordinal.Basic

@[expose] public section

open Filter

namespace MathlibExt.SetTheory.DiagonalIntersectionWanted

universe u

/-- The diagonal intersection of a family of sets in a normal, nonprincipal, κ-complete
ultrafilter on the initial ordinal of a measurable cardinal κ belongs to the ultrafilter.

Sources: P. Koepke, *Set Theory*, winter semester 2018/19, §21, Lemma 177(b) and its proof,
pp. 66–67; K. J. Williams, *Math 655 lecture notes, Part 1.1: Measurable cardinals* (2019), §4,
Definitions 33–34, Proposition 39 (reverse implication) and Proposition 41, pp. 11–12. -/
theorem_wanted diagonalInter_mem_of_isNormal {κ : Cardinal.{u}}
    (hκ : MetaMathlibExt.IsMeasurable κ) (U : Ultrafilter κ.ord.ToType)
    (hnormal : U.IsNormal) (hnonprincipal : (U : Filter κ.ord.ToType) ≤ Filter.cofinite)
    (hcomplete : CardinalInterFilter (U : Filter κ.ord.ToType) κ)
    (X : κ.ord.ToType → Set κ.ord.ToType) (hX : ∀ i, X i ∈ U) :
    {α | ∀ i, i < α → α ∈ X i} ∈ U

end MathlibExt.SetTheory.DiagonalIntersectionWanted
