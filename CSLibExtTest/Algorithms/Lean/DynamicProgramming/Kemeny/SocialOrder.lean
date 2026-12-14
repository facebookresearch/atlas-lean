/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny.SocialOrder

/-! The computed numeric score is the score of an actual Kemeny strict social order. -/

namespace Cslib.Algorithms.Lean.Kemeny.TestsSocialOrder

open MathlibExt.GameTheory.SocialChoice
open MetaMathlibExt.Complexity.NPComplete.KemenyScore
example {m votes s l} (h : solve m votes = some (s, l)) :
    ∃ wf : WellFormed (m,votes,0), ∃ perm : l.Perm (List.range m),
      IsKemenyRanking (profile votes wf) (strictOrder l perm) ∧
        kemenyScore (profile votes wf) (strictOrder l perm) = s := social_optimal h

end Cslib.Algorithms.Lean.Kemeny.TestsSocialOrder
