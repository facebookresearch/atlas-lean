/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace Equiv.Perm

/-- For `n ≥ 5`, the normal subgroups of the symmetric group on `Fin n` are exactly
the trivial subgroup, the alternating group, and the whole symmetric group.

Source: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 4, Corollary 4.37,
https://www.jmilne.org/math/CourseNotes/GT.pdf. -/
theorem_wanted normal_iff_eq_bot_or_eq_alternatingGroup_or_eq_top_wanted
    (n : ℕ) (hn : 5 ≤ n) (N : Subgroup (Perm (Fin n))) :
    N.Normal ↔ N = ⊥ ∨ N = alternatingGroup (Fin n) ∨ N = ⊤

end Equiv.Perm
