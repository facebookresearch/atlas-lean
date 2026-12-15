/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DataProcessingEquality

open InformationTheory

-- Equality identifies the reverse conditional independence even when some atoms are missing.
example (p : PMF (Bool × Bool × Bool))
    (h : finiteConditionalMutualInformation (p.map fun t => (t.1,t.2.2,t.2.1)) = 0)
    (e : finiteMutualInformation (p.map fun t => (t.1,t.2.1)) =
      finiteMutualInformation (p.map fun t => (t.1,t.2.2))) :
    finiteConditionalMutualInformation p = 0 := by
  rw [← (finiteMutualInformation_dataProcessing_equality p h).1, e, sub_self]
