/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RecaptureSizeBias
import Mathlib.Tactic

open Finset InformationTheory

-- Three of seven objects carry marks. Sampling two produces bias 4/7, whereas
-- sampling four attains exact unbiasedness.
example : let E := fun n : ℕ => ∑ x ∈ range (n+1),
      ((Nat.choose 3 x:ℝ)*Nat.choose 4 (n-x)/Nat.choose 7 n)*
        (((3+1:ℕ):ℝ)*(n+1:ℕ)/(x+1:ℕ)-1)
    (7:ℝ)-E 2=4/7 ∧ E 4=7 := by
  intro E
  have lo := (recapture_size_bias 3 4 2 (by decide)).2.1
  have hi := (recapture_size_bias 3 4 4 (by decide)).2.2.2.mpr le_rfl
  exact ⟨by convert lo using 1; norm_num [Nat.choose],hi⟩
