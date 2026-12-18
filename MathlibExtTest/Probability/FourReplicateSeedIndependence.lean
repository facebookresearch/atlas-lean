/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FourReplicateSeedIndependence
import Mathlib.Tactic

/-! # A sharp replicate count for seedwise independence

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5, pairwise independence, pp. 64–65; §3.6, moment calculations, p. 76. Vadhan uses pairwise independence and computes moments of signed tests. The four-replicate certificate and matching three-copy counterexample are proved here. -/

namespace FourReplicateSeedIndependenceTest
open MathlibExt.Probability.FourReplicateSeedIndependence
example : terms (fun _ : Unit ↦ 1) (fun _ ↦ 1/2) (fun _ ↦ 1/2) (fun _ ↦ 1/2)=
    (1/4,1/8,1/16) := by norm_num [terms]
end FourReplicateSeedIndependenceTest
