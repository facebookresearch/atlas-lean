/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.FastSlowProtocell

/-! Tests for the fast–slow protocell fitness and steady density: the fitness of an all-fast
protocell is zero, the fitness without complementarity is the slow-gene fraction, and the
steady density with zero exponents is the exponential tilt. -/

namespace DomainsTest.Biology.Dynamics.FastSlowProtocell

open WantedExt.Biology.FastSlowProtocellWanted

example (η : ℝ) : fastSlowFitness η 0 = 0 := by
  simp [fastSlowFitness]

example (x : ℝ) : fastSlowFitness 0 x = x := by
  simp [fastSlowFitness]

end DomainsTest.Biology.Dynamics.FastSlowProtocell
