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

/-- **A countable group is amenable exactly when it admits a right Følner sequence.**
Here amenability is the left Følner condition. The sequence consists of nonempty finite
sets $F_n$ such that $|F_n g \mathbin{\triangle} F_n|/|F_n|$ tends to zero for each fixed
$g \in G$.

Source: T. G. Ceccherini-Silberstein, A. Machì and F. Scarabotti, *Amenable groups and
cellular automata*, Annales de l'Institut Fourier 49 (1999), §4, Theorem 2, p. 678
(left finite-set criterion).

Source: T. Ceccherini-Silberstein and M. Coornaert, *Linear cellular automata: Garden of
Eden Theorem, L-surjunctivity and group rings*, Algebra and Discrete Mathematics, no. 2
(2006), §1.4, pp. 26–27 (countable criterion with left translates; the finite test set
in (1.2) must be nonempty).

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and
new*, arXiv:1707.08898v2, §5.1, Definition 5.1 and (5.1)–(5.3) (right translates). -/
public theorem_wanted countable_folner_criterion (G : Type*) [Group G] [Countable G]
    [DecidableEq G] :
    IsAmenable G ↔ ∃ F : ℕ → Finset G, RightFolner.IsRightFolnerSequence F

end MathlibExt.GroupTheory.CountableFolnerCriterionWanted
