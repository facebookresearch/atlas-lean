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
public import MathlibExt.Logic.PositiveRelevantCompleteOfNeE
public import MathlibExt.Logic.PositiveRelevantBasicComplete

/-!
# Completeness for positive relevant logics

The results `complete_of_ne_e`, proved in `MathlibExt.Logic.PositiveRelevantCompleteOfNeE`, and
`basic_complete`, proved in `MathlibExt.Logic.PositiveRelevantBasicComplete`, are the
canonical-model results reported in S. B. Knudstorp, *Undecidability in relevant logic*,
[§2.2](https://arxiv.org/abs/2605.29880v2). The soundness inclusions go in the opposite direction
and do not imply these claims. The strict inclusions `C⁺ ⊊ T⁺ ⊊ E⁺ ⊊ R⁺` stated in the same section
are `properExtensions`, in `MathlibExt.Logic.PositiveRelevant.Separation`.
-/

public section

namespace MathlibExt.Logic.PositiveRelevant

end MathlibExt.Logic.PositiveRelevant
