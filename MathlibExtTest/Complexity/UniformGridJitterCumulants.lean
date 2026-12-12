/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UniformGridJitterCumulants
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- This symmetric quadrature exactly matches the Gaussian moments through degree six.
-- Enumerating its independent sum with the three-point grid checks both cancellations.
example :
    let E := fun f : ℚ → ℚ => 7/18*f 0+(f 1+f (-1))/4+(f 2+f (-2))/20+(f 3+f (-3))/180
    let m := fun k : ℕ => E fun z => ((z-2)^k+z^k+(z+2)^k)/3
    E (fun z => z^2)=1 ∧ E (fun z => z^4)=3 ∧ E (fun z => z^6)=15 ∧
      m 4-3*(m 2)^2= -32/3 ∧ m 6-15*m 4*m 2+30*(m 2)^3=1664/9 := by
  intro E m; norm_num [E,m]
