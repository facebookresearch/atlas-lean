/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeShiftProbeRandomization
import Mathlib.Tactic

open InformationTheory Finset

-- Mix equal phases on three four-cycles: one alternating, the other two doublets.
-- Every delay has at least eight mismatches among twelve starting phases.
example : let s : Equiv.Perm (Fin 3 × Fin 4) := (Equiv.refl _).prodCongr (Equiv.addRight 1)
    let f := fun i : Fin 3 × Fin 4 => if i.1=0 then decide (i.2.val%2=1) else decide (i.2.val<2)
    let d := fun k : ℕ => ∑ i,if f i=f ((s^[k]) i) then 0 else 1
    8≤d 1 ∧ 8≤d 2 ∧ 8≤d 3 := by
  intro s f d
  have e := (three_shift_probe_randomization s f).1.mpr (by decide)
  change 2*Fintype.card (Fin 3 × Fin 4)≤3*d 1 ∧
    2*Fintype.card (Fin 3 × Fin 4)≤3*d 2 ∧ 2*Fintype.card (Fin 3 × Fin 4)≤3*d 3 at e
  norm_num at e; obtain ⟨a,b,c⟩ := e; exact ⟨by omega,by omega,by omega⟩
