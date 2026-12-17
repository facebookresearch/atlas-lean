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
public import Mathlib.SetTheory.Cardinal.Cofinality.Club

@[expose] public section

namespace MathlibExt.SetTheory.NormalMeasureWanted

universe u

/-- Every closed unbounded subset of a measurable cardinal belongs to every normal,
nonprincipal, κ-complete ultrafilter on its initial ordinal.

Sources: P. Koepke, *Set Theory*, winter semester 2018/19, §21, Lemma 177;
K. J. Williams, *Math 655 lecture notes, Part 1.1: Measurable cardinals* (2019),
Definition 34, Exercise 40 and Proposition 41. -/
theorem_wanted mem_of_isClub_of_isNormal {κ : Cardinal.{u}}
    (hκ : MetaMathlibExt.IsMeasurable κ) (U : Ultrafilter κ.ord.ToType)
    (hU_normal : U.IsNormal)
    (hU_nonprincipal : (U : Filter κ.ord.ToType) ≤ Filter.cofinite)
    (hU_complete : CardinalInterFilter (U : Filter κ.ord.ToType) κ)
    {C : Set κ.ord.ToType} (hC : IsClub C) : C ∈ U

end MathlibExt.SetTheory.NormalMeasureWanted
