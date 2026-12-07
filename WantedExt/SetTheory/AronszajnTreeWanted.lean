/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.SetTheory.Tree.Aronszajn

@[expose] public section

namespace MathlibExt.SetTheory.AronszajnTreeWanted

/-- There exists an Aronszajn tree: a tree of height ω₁ with countable levels and no
uncountable branch. See J. D. Monk, *Notes on Set Theory*, July 22, 2024 edition,
Chapter 22, Theorem 22.3 (http://euclid.colorado.edu/~monkd/full.pdf). -/
theorem_wanted exists_isAronszajnTree :
    ∃ (T : Type) (_ : PartialOrder T) (_ : WellFoundedLT T), MetaMathlibExt.IsAronszajnTree T

end MathlibExt.SetTheory.AronszajnTreeWanted
