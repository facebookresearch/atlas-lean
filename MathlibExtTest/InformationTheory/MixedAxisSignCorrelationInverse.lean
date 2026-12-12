/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MixedAxisSignCorrelationInverse
import Mathlib.Tactic

open Real Set MeasureTheory InformationTheory

-- Equal analog and sign correlations of one half force coincident axes
-- on exactly half of trials, not a weaker correlation shared by every trial.
example (a p : ℝ) (ha : a∈Ioc (0:ℝ) (π/2)) (hp : p∈Ioc (0:ℝ) 1)
    (raw : p*sin a=1/2)
    (bit : p*(((∫ _ in -(π/2)..(-a),(-1:ℝ))+(∫ _ in -a..π/2,(1:ℝ)))/π)=1/2) :
    a=π/2 ∧ p=1/2 := by
  have h := mixed_axis_sign_correlation_inverse (1/2) (1/2) (by constructor <;> norm_num)
  have e := ((h.2.2.2.1 a p ⟨ha,hp,raw,bit⟩).2).mp rfl
  exact ⟨e,by simpa only [e,sin_pi_div_two,mul_one] using raw⟩
