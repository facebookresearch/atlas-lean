/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Logic.PositiveRelevant.Correspondence
public import MathlibExt.Logic.PositiveRelevant.Separation
public import MathlibExt.Logic.PositiveRelevantBasicComplete

/-!
# Completeness for positive relevant logics

This module states canonical-model results reported in S. B. Knudstorp,
*Undecidability in relevant logic*, [§2.2](https://arxiv.org/abs/2605.29880v2). The soundness
inclusions go in the opposite direction and do not imply these claims. The strict inclusions
`C⁺ ⊊ T⁺ ⊊ E⁺ ⊊ R⁺` stated in the same section are `properExtensions`, in
`MathlibExt.Logic.PositiveRelevant.Separation`. `basic_complete` is proved in
`MathlibExt.Logic.PositiveRelevantBasicComplete`.
-/

public section

namespace MathlibExt.Logic.PositiveRelevant

/-- For TWJ⁺, C⁺, T⁺ and R⁺: every formula valid throughout the indicated structural class
is Hilbert-derivable (§2.2). For TWJ⁺ this is the completeness half of the article's
soundness-and-completeness statement. No completeness assertion is made here for the
right-normal subclass used to prove positive E⁺ soundness. -/
public theorem_wanted complete_of_ne_e (L : System) (hne : L ≠ .e) :
    classLogic.{0} (fun F => F.ForSystem L) ⊆ L.logic

end MathlibExt.Logic.PositiveRelevant
