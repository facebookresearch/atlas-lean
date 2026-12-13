/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleFaultSignPanelInverse
import Mathlib.Tactic

open InformationTheory

-- The zero first report hides its source mean -1/2 unless the pair data are used.
example (A B C X Y Z : ℝ) (total : A+B+C=1) (p : A<1 ∧ B<1 ∧ C<1)
    (nz : X≠0 ∧ Y≠0 ∧ Z≠0)
    (read : (A*X,B*Y,C*Z,-A*Y*Z,-B*X*Z,-C*X*Y)=(0,1/10,12/25,0,4/25,3/40)) :
    A=0 ∧ B=2/5 ∧ C=3/5 ∧ X= -1/2 ∧ Y=1/4 ∧ Z=4/5 := by
  apply (single_fault_sign_panel_inverse A B C 0 (2/5) (3/5) X Y Z (-1/2) (1/4) (4/5)
    total (by norm_num) p (by norm_num) nz (by norm_num)).mp
  convert read using 1; norm_num
