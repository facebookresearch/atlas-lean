/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FiniteGroupNoise

open InformationTheory

example {G : Type*} [Fintype G] [Group G] :
    finiteMutualInformation ((PMF.uniformFintype G).bind fun x =>
      ((PMF.pure (1 : G)).map (x * ·)).map (Prod.mk x)) = Real.logb 2 (Fintype.card G) := by
  simpa only [shannonEntropy_pure, sub_zero] using (uniform_group_noise_information (PMF.pure (1 : G))).2
