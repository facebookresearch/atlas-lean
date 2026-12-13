/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ErasureAuxiliaryInformation

open InformationTheory

-- At full erasure even an auxiliary variable perfectly correlated with the input loses everything.
example (p : PMF (Bool × Bool)) :
    finiteMutualInformation (p.bind fun t => (erasureChannel 1 le_rfl t.2).map (Prod.mk t.1)) = 0 := by
  simpa using erasure_auxiliary_information p 1 le_rfl
