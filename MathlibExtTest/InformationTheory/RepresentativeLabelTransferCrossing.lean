/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RepresentativeLabelTransferCrossing
import Mathlib.Tactic

open InformationTheory Set

-- Two possible transfers from a 0.4 donor to a 0.2 receiver cannot match all three
-- channels, even if the second monitor chooses its gain and offset freely.
example : let S := (6/25:ℝ); let a := (2/5:ℝ); let b := (1/5:ℝ)
    let T := fun e => S-2*e*(a-b-e)
    let d := fun e => e*(2+T e-2*a+e)/(2*a); let r := fun e => e*(2+T e-2*b-e)/(2*b)
    let obs := fun e g c : ℝ => (![c-g*d e,c+g*r e,c] : Fin 3 → ℝ)
    ¬∃ G>0,∃ C : ℝ,obs (1/20) 1 0=obs (1/25) G C := by
  intro S a b T d r obs; rintro ⟨G,Gp,C,eq⟩
  have h := representative_label_transfer_crossing a b S (by norm_num [b]) (by norm_num [a,b])
    (by norm_num [a,b]) (by norm_num [a,b,S]) (1/20) (1/25) (by norm_num [a,b])
    (by norm_num [a,b])
  have bad := ((h.1 1 G 0 C (by norm_num) Gp).mp eq).1; norm_num at bad
