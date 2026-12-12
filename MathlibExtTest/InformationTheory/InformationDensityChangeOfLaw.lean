/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.InformationDensityChangeOfLaw

-- A positive input row may still have output symbols of zero joint mass.
example (p : PMF (Bool × Bool)) (x : Bool) (h : 0 < ((p.map Prod.fst) x).toReal) :
    (∑ y, if 0 < (p (x,y)).toReal then ((p.map Prod.snd) y).toReal else 0) =
    ∑ y, ((p (x,y)).toReal / ((p.map Prod.fst) x).toReal) *
      Real.exp (-Real.log ((p (x,y)).toReal / (((p.map Prod.fst) x).toReal *
        ((p.map Prod.snd) y).toReal))) := by
  simpa only [mul_one] using (InformationTheory.informationDensity_change_of_law p (fun _ _ => 1)).2 x h
