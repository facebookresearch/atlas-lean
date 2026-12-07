/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Countable.Defs
public import MathlibExt.GroupTheory.AmenableGroup
public import MathlibExt.GroupTheory.RightFolnerSequence

/-!
# The countable Følner criterion

A countable group satisfies the left Følner condition if and only if it admits a right
Følner sequence. The forward direction inverts left Følner sets; the converse inverts one
late sequence element.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CountableFolnerCriterionWanted

/-- **Countable Følner criterion.** A countable group `G` satisfies the left Følner condition
(`IsAmenable`) if and only if it admits a right Følner sequence: there is `F : ℕ → Finset G`
with `RightFolner.IsRightFolnerSequence F`.

Sources: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and
new*, arXiv:1707.08898v2, §5.1, Definition 5.1 and equations (5.1)–(5.3) for the
right-sequence convention and Example 5.2 for finite groups; T. G. Ceccherini-Silberstein,
A. Machì and F. Scarabotti, *Amenable groups and cellular automata*, Annales de l'Institut
Fourier 49(2) (1999), 673–685, §4, Theorem 2, p. 678 for Følner's left finite-set criterion;
T. Ceccherini-Silberstein and M. Coornaert, *Linear cellular automata: Garden of Eden
Theorem, L-surjunctivity and group rings*, Algebra and Discrete Mathematics, no. 2 (2006),
22–35, §1.4, pp. 26–27 for the countable Følner-sequence criterion. -/
public theorem_wanted countable_folner_criterion (G : Type*) [Group G] [Countable G]
    [DecidableEq G] :
    IsAmenable G ↔ ∃ F : ℕ → Finset G, RightFolner.IsRightFolnerSequence F

end MathlibExt.GroupTheory.CountableFolnerCriterionWanted
