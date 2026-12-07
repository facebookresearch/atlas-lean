/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.GroupTheory.RightFolnerSequence

@[expose] public section

open Filter
open scoped Topology Pointwise

namespace MathlibExt.GroupTheory.FiniteThickeningIsNegligibleWanted

/-- Finite thickening is negligible along a right Følner sequence.

For a right Følner sequence `F` in a countable group `G`
(`RightFolner.IsRightFolnerSequence`) and a finite set `S : Finset G`, the proportion of the
thickening `F n * S = {f * s | f ∈ F n, s ∈ S}` lying outside `F n` tends to zero. No symmetry
or identity-element assumption on `S` is needed; the empty thickening (`S = ∅`) gives ratio
zero via `F n * ∅ = ∅`.

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*,
arXiv:1707.08898v2, Lemma 5.11 and its proof. -/
public theorem_wanted finite_thickening_is_negligible {G : Type*} [Group G] [Countable G]
    [DecidableEq G] (F : ℕ → Finset G) (hF : RightFolner.IsRightFolnerSequence F)
    (S : Finset G) :
    Tendsto (fun n ↦ ((((F n * S) \ (F n)).card : ℝ) / (F n).card)) atTop (𝓝 0)

end MathlibExt.GroupTheory.FiniteThickeningIsNegligibleWanted
