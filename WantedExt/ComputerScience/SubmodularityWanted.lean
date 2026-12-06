/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.MaxNTimesCoverage

namespace Cslib.Algorithms.Lean.MaxNTimesCoverage

open Finset

/-- **Diminishing marginal returns characterize submodularity.** For a real-valued function
on subsets of a finite ground type, the union/intersection inequality is equivalent to
`IsSubmodular`. If the function is also monotone, its gain from any set `A` to any set `B`
is at most the sum of the gains from individually adding the elements of `B \ A` to `A`.

G. L. Nemhauser, L. A. Wolsey and M. L. Fisher, "An Analysis of Approximations for Maximizing
Submodular Set Functions I", Mathematical Programming 14 (1978). -/
public theorem_wanted submodularity_characterization {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) :
    ((∀ A B : Finset E, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) ↔ IsSubmodular f) ∧
    (IsSubmodular f → Monotone f → ∀ A B : Finset E,
      f B - f A ≤ ∑ x ∈ B \ A, (f (insert x A) - f A))

end Cslib.Algorithms.Lean.MaxNTimesCoverage
