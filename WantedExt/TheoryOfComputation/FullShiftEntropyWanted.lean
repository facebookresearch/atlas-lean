/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.RightFolnerSequence
public import MathlibExt.Dynamics.SymbolicDynamics.FolnerPatternEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Entropy of the full shift

The pattern entropy of the full shift along a right Følner sequence equals `log |A|`.
-/

@[expose] public section

namespace Cslib.FullShiftEntropyWanted

/-- **Entropy of the full shift.** For a countable group `G`, a finite nonempty alphabet `A`,
and a right Følner sequence `F`, the pattern entropy of the full shift `A ^ G` along `F`
equals `log |A|`. The full shift is the set of all configurations, `Set.univ`.

Source: T. Ceccherini-Silberstein and M. Coornaert, _The Garden of Eden theorem: old and
new_, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.2, immediately after
equation (5.12). -/
public theorem_wanted folner_full_shift_entropy_eq_log_card {G A : Type*}
    [Group G] [Countable G] [DecidableEq G] [Fintype A] [Nonempty A]
    (F : ℕ → Finset G) (hF : RightFolner.IsRightFolnerSequence F) :
    Cslib.FolnerPatternEntropyWanted.patternEntropy F (Set.univ : Set (G → A)) =
      Real.log (Fintype.card A)

end Cslib.FullShiftEntropyWanted
