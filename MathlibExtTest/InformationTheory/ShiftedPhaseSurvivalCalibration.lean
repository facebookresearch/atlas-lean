/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ShiftedPhaseSurvivalCalibration
import Mathlib.Tactic

open Set InformationTheory

-- The unshifted survival is identical for both parameter triples at every
-- odd and even horizon, despite different one-tick survivals after shifting.
example (a b c d : ℕ → ℝ) (za : a 0=1) (zb : b 0=1) (zc : c 0=1) (zd : d 0=1)
    (ra : ∀ j, a (j+1)=(1/4)*b j) (rb : ∀ j, b (j+1)=(3/4)*a j)
    (rc : ∀ j, c (j+1)=(3/10)*d j) (rd : ∀ j, d (j+1)=(5/8)*c j) (k : ℕ) :
    let U := fun i => (1/2)*a i+(1-1/2)*b i
    let V := fun i => (5/13)*c i+(1-5/13)*d i
    U (2*k)=V (2*k) ∧ U (2*k+1)=V (2*k+1) ∧
      (1/2)*b 1+(1-1/2)*a 1≠(5/13)*d 1+(1-5/13)*c 1 := by
  intro U V
  have law := (shifted_phase_survival_calibration (1/2) (1/2) (3/16)
    (by constructor <;> norm_num) (by constructor <;> norm_num)).2.2
  have e := law (1/4) (3/4) (1/2) a b za zb ra rb k
  have f := law (3/10) (5/8) (5/13) c d zc zd rc rd k
  refine ⟨e.1.trans (by convert f.1.symm using 1; norm_num),
    e.2.trans (by convert f.2.symm using 1; norm_num),?_⟩
  rw [ra 0,rb 0,rc 0,rd 0,za,zb,zc,zd]; norm_num
