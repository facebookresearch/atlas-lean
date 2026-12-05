/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.SetTheory.InfinitaryCombinatorics.Diamond
public import MathlibExt.SetTheory.Tree.Suslin

/-! # Diamond implies the existence of a Suslin tree -/

public section

namespace MetaMathlibExt

open Cardinal

/-- If diamond holds at `ℵ₁`, there exists a Suslin tree: a tree of height `ω₁` with countable
levels and no uncountable chain or antichain.

Source: J. D. Monk, *Notes on Set Theory*, July 22, 2024, Chapter 23, Theorem 23.16 (p. 422),
<https://euclid.colorado.edu/~monkd/full.pdf>. -/
theorem_wanted diamond_aleph_one_implies_exists_suslin_tree.{u}
    (h : Diamond (ℵ₁ : Cardinal.{u})) :
    ∃ (α : Type u) (po : PartialOrder α) (wf : @WellFoundedLT α po.toLT),
      @IsSuslinTree α po wf

end MetaMathlibExt

end
