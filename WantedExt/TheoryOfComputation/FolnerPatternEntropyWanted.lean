/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.RightFolnerSequence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Dynamics.SymbolicDynamics.FolnerPatternEntropy

/-!
# Pattern entropy along a Følner sequence

The set of patterns of a set of configurations on a finite window, the pattern
entropy along a fixed right Følner sequence, and its `log |A|` bound.
-/

@[expose] public section

namespace Cslib.FolnerPatternEntropyWanted

/-- **Pattern entropy upper bound.** For a countable group `G`, a finite nonempty alphabet `A`, a right
Følner sequence `F`, and a nonempty set `X` of configurations, the pattern entropy of `X` along
`F` is at most `log |A|`. The set `X` need be neither closed nor shift-invariant.

Source: T. Ceccherini-Silberstein and M. Coornaert, _The Garden of Eden theorem: old and
new_, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.2, equation (5.12) and the
entropy bound immediately following it. -/
public theorem_wanted folner_pattern_entropy_le_log_card {G A : Type*}
    [Group G] [Countable G] [DecidableEq G] [Fintype A] [Nonempty A]
    (F : ℕ → Finset G) (hF : RightFolner.IsRightFolnerSequence F)
    (X : Set (G → A)) (hX : X.Nonempty) :
    patternEntropy F X ≤ Real.log (Fintype.card A)

end Cslib.FolnerPatternEntropyWanted
