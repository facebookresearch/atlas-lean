/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.LogisticPatchCharacteristics

open AgeStructuredPatch Set

example {ι : Type*} [Fintype ι] (P : LogisticWindow ι) : 0 < P.B :=
  P.alpha_pos.trans P.alpha_lt
