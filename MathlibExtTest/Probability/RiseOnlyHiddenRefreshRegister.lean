/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RiseOnlyHiddenRefreshRegister
import Mathlib.Tactic

/-! # Rise-only probes of random coordinate refresh

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, p. 36. Vadhan considers one-step updates of a walk. This walk updates one bit and may fail to log an upward change. -/

namespace RiseOnlyHiddenRefreshRegisterTest
open MathlibExt.Probability.RiseOnlyHiddenRefreshRegister

example : (scan 4 2 (1/2) (1/4)).1 = (scan 8 2 (3/4) (1/3)).1 ∧
    (scan 4 2 (1/2) (1/4)).2.2.2 ≠ (scan 8 2 (3/4) (1/3)).2.2.2 := by norm_num [scan]

end RiseOnlyHiddenRefreshRegisterTest
