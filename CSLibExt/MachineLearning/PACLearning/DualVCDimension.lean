/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.VCDimension

/-! # The evaluation dual of a Boolean concept class -/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

/-- The evaluation dual of a Boolean concept class `C` is a class on the subtype of
concepts belonging to `C`. For each point `x` in the original domain, it contains the
concept that labels `c` by the value of `c` at `x`.

This is the dual class used in Moran and Yehudayoff, *Sample Compression Schemes for
VC Classes*, Claim 1.5. -/
def evaluationDual {α : Type*} (C : ConceptClass α Bool) : ConceptClass C Bool :=
  Set.range fun x : α => fun c : C => c.val x

end Cslib.MachineLearning.PACLearning
