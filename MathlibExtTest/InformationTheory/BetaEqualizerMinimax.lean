/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BetaEqualizerMinimax

open InformationTheory Real Finset

-- Even at the endpoint p = 0, a single draw incurs the equalizer risk 1/16.
example := by
  have h := (beta_equalizer_minimax 1 (by decide)).1 0 (by constructor <;> norm_num)
  norm_num at h
  exact h
