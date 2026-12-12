/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.QPochhammer

namespace MetaMathlibExt.QPochhammer

example (a q : ℂ) :
    qPochhammerInfRaw a q = ∏' n : ℕ, (1 - a * q ^ n) := qPochhammerInfRaw_eq_tprod a q

example (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInf a q hq = ∏' n : ℕ, (1 - a * q ^ n) :=
  (hasProd_qPochhammerInf a q hq).tprod_eq.symm

example (a : ℂ) :
    HasProd (fun n : ℕ => (1 - a * (0 : ℂ) ^ n))
      (qPochhammerInf a 0 (by simp)) :=
  hasProd_qPochhammerInf a 0 (by simp)

example :
    HasProd (fun n : ℕ => (1 - (1 : ℂ) * (0 : ℂ) ^ n))
      (qPochhammerInf 1 0 (by simp)) :=
  hasProd_qPochhammerInf 1 0 (by simp)

example : qPochhammerInf 1 0 (by simp) = 0 := by simp

example (q : ℂ) (hq : ‖q‖ < 1) : qPochhammerInf 0 q hq = 1 := by simp

example (q : ℂ) (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => (1 - (0 : ℂ) * q ^ n))
      (qPochhammerInf 0 q hq) :=
  hasProd_qPochhammerInf 0 q hq

example : qPochhammerInfRaw 2 1 = 1 := qPochhammerInfRaw_two_one

-- Both products have value 1 at zero, computed independently of their identification.
example : qPochhammerInfRaw 0 0 = 1 ∧ eulerFunction (0 : ℂ) = 1 := by
  rw [qPochhammerInfRaw_eq_tprod, eulerFunction_eq_tprod (by simp : ‖(0 : ℂ)‖ < 1)]
  simp

example (q : ℂ) (hq : ‖q‖ < 1) : qPochhammerInfRaw q q = eulerFunction q :=
  qPochhammerInfRaw_eq_eulerFunction hq

end MetaMathlibExt.QPochhammer
