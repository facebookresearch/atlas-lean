/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ReservoirSnapshotInnovation
import Mathlib.Tactic

open Finset InformationTheory

-- Two slots retain 0 and 2 after three arrivals. On seeing a 3, the variance
-- of the new error increment is 6, including the no-replacement outcome.
example : let y : Fin 2 → ℝ := ![0,2]; let A := fun z : Fin 2 → ℝ => (∑ i,z i)/2
    let e := fun z => 4*A z-3*A y-3
    (1-(2:ℝ)/4)*(e y)^2+(∑ i : Fin 2,e (Function.update y i 3)^2)/4=6 := by
  intro y A e; have h := ((reservoir_snapshot_innovation 1).2 3 y 3 (by decide)).2
  calc _ = 2*((∑ i : Fin 2,(y i-A y)^2)/2)+(3-A y)^2 := by
           norm_num only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at h ⊢
           simpa only [one_mul,e,A] using h
       _ = 6 := by norm_num [y,A,Fin.sum_univ_two]
