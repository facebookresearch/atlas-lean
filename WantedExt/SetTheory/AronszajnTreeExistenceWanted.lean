/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.SetTheory.Tree.Aronszajn

/-!
# Existence of an Aronszajn tree

Monk constructs countable levels of injections from countable ordinals into `ℕ`, ordered by
extension. A chain of length `ω₁` would give an injection from `ω₁` into `ℕ`.
-/

@[expose] public section

namespace MetaMathlibExt

universe u

/-- There exists a tree of height `ω₁` whose levels and chains are all countable.
See J. D. Monk, *Notes on Set Theory* (July 22, 2024), Theorem 22.3. -/
public theorem_wanted exists_isAronszajnTree :
    ∃ (T : Type u) (_ : PartialOrder T) (_ : WellFoundedLT T), IsAronszajnTree T

end MetaMathlibExt
