/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CutScoreRevealCertificates
import Mathlib.Tactic

/-! # Certificates for the exact score of a partially revealed cut

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, cut objective and random vertex labels, pp. 31–32; §3.4, fixing coin prefixes, pp. 59–60. Vadhan counts edges between different labels and considers fixing random bits. The certificate for arbitrary completions of a partial labeling is proved here. -/

open MathlibExt.Combinatorics.CutScoreRevealCertificates
namespace CutScoreRevealCertificatesTest
-- One crossing edge of weight two counts once despite its two orientations.
example : score (fun i j : Bool ↦ if i=j then 0 else 2) id = 2 := by
  norm_num [score,Fintype.sum_bool]
end CutScoreRevealCertificatesTest
