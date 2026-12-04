/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.UniformBoundModL

open MetaMathlibExt.UniformBoundModL

-- `primeRatio` is monotone.
example (s : ℝ) (hs : 1 < s) : primeRatio {2} s ≤ primeRatio {2, 3} s :=
  primeRatio_mono (fun _ _ hp ↦ Or.inl hp) hs

-- The density form of Chebotarev implies the Frobenius form.
example (h : ChebotarevDensity) : MetaMathlibExt.FrobeniusFillsImage.ChebotarevFrob :=
  chebotarevFrob_of_chebotarevDensity h
