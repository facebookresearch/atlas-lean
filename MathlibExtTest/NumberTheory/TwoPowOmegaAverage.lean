/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoPowOmegaAverage

open Finset Filter Real Asymptotics

example : (fun N : ℕ => (∑ n ∈ Ioc 0 N, (2 : ℝ) ^ n.primeFactors.card) -
    (6 / π ^ 2) * N * log N) =O[atTop] (fun N : ℕ => (N : ℝ)) :=
  MetaMathlibExt.sum_twoPowOmega_error_isBigO

#print axioms MetaMathlibExt.sum_twoPowOmega_error_isBigO
