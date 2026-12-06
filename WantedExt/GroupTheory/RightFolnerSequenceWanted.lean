/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.RightFolnerSequence

open Filter
open scoped Topology symmDiff

namespace RightFolner

/-- In a countable group, a sequence of finite subsets is right Følner exactly when every
set is nonempty and, for every fixed `g`, the cardinality of its symmetric difference with
its right translate, divided by its own cardinality, tends to zero. Here `translate F g`
is the image of `F` under `f ↦ f * g`. No nesting or exhaustion is required.

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*,
[arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Definition 5.1 and (5.1)–(5.3). -/
public theorem_wanted isRightFolnerSequence_iff_symmDiff
    (G : Type*) [Group G] [Countable G] [DecidableEq G] (F : ℕ → Finset G) :
    IsRightFolnerSequence F ↔
      (∀ n : ℕ, (F n).Nonempty) ∧
        ∀ g : G, Tendsto
          (fun n : ℕ ↦ ((translate (F n) g ∆ F n).card : ℝ) / (F n).card)
          atTop (𝓝 0)

end RightFolner
