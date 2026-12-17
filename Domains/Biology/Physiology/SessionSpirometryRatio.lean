/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic

/-!
# The reported FEV₁/FVC ratio of a spirometry session

The session ratio divides the largest eligible FEV₁ reading by the largest eligible FVC reading
of one testing set; a quantity's eligible readings are its acceptable readings, or its usable
readings when none is acceptable (`sessionRatio`).

Source: B. L. Graham et al., "Standardization of Spirometry 2019 Update", American Journal of
Respiratory and Critical Care Medicine 200 (2019), e70–e88, "Reported Values" and Table 9,
https://doi.org/10.1164/rccm.201908-1590ST.
-/

@[expose] public section

namespace MathlibExt.Biology.Physiology.Spirometry

open Classical in
/-- The reported FEV₁/FVC ratio of one spirometry testing set, before or after a bronchodilator
(the two sets are not combined). The inputs are the set's acceptable and usable FEV₁ readings and
its acceptable and usable FVC readings, in the same volume units, the quality flags being those
of Table 7 of the standard. For FEV₁, let `E` be the acceptable readings, or the usable readings
if none is acceptable; form `C` from the FVC readings by the same rule. When `E` and `C` are
nonempty and `max C > 0`, the reported ratio is `max E / max C`, a dimensionless number; the two
largest readings may come from different maneuvers. Otherwise the construction has no value
(`none`).

Source: B. L. Graham et al., "Standardization of Spirometry 2019 Update", American Journal of
Respiratory and Critical Care Medicine 200 (2019), e70–e88, "Reported Values", opening
paragraph and Table 9; Table 7 gives the quality criteria,
https://doi.org/10.1164/rccm.201908-1590ST. -/
noncomputable def sessionRatio (acceptableFEV₁ usableFEV₁ acceptableFVC usableFVC : Finset ℝ) :
    Option ℝ :=
  let E := if acceptableFEV₁.Nonempty then acceptableFEV₁ else usableFEV₁
  let C := if acceptableFVC.Nonempty then acceptableFVC else usableFVC
  if h : E.Nonempty ∧ C.Nonempty then
    if 0 < C.max' h.2 then some (E.max' h.1 / C.max' h.2) else none
  else none

end MathlibExt.Biology.Physiology.Spirometry
