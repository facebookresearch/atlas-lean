/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AgreementVerificationScoreTurn
import Mathlib.Tactic

-- Audit the four joint cells of an independent truth and sampled forecast.
-- For a skew truth the interior optimum at the larger floor is neither the
-- truthful report nor the hard majority report. Lowering the floor reverses
-- the comparison with hard majority. Full verification favors truth.
example :
    let bern := fun (p : ℚ) (b : Bool) => if b then p else 1-p
    let value := fun (b : Bool) => if b then (1:ℚ) else 0
    let risk := fun (a p x : ℚ) => ∑ i : Bool, ∑ j : Bool,
      bern p i*bern x j*(if i=j then 1 else a)*(x-value i)^2
    let p : ℚ := 21/34
    risk (1/2) p (3/4)<risk (1/2) p p ∧ risk (1/2) p (3/4)<risk (1/2) p 1 ∧
      risk (1/4) p 1<risk (1/4) p (3/4) ∧ risk 1 p p<risk 1 p (3/4) := by norm_num
