/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourColor.Part

/-! # Kernel evaluation of the part operations

Range comparison and part refinement, evaluated by the kernel. -/

namespace MetaMathlibExt.FourColor

open SubpartLoc

example : cmpRange .pr55 .pr59 = .subset := by decide +kernel

example : cmpRange .pr59 .pr55 = .straddle := by decide +kernel

example : cmpRange .pr55 .pr66 = .disjoint := by decide +kernel

example : goodSplit spoke 0 5 (Part.pcons_ 5) = true := by decide +kernel

/-- Splitting the first spoke of the free part of arity 5 at 5. -/
example : splitPart spoke 0 5 true (Part.pcons_ 5) =
    .cons .pr55 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
      (.cons .pr59 .pr59 .nil)))) := by
  decide +kernel

example : splitPart spoke 0 5 false (Part.pcons_ 5) =
    .cons .pr69 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59 (.cons .pr59 .pr59
      (.cons .pr59 .pr59 .nil)))) := by
  decide +kernel

example : cmpPart (splitPart spoke 0 5 true (Part.pcons_ 5)) (Part.pcons_ 5) = .subset := by
  decide +kernel

example : cmpPart (splitPart spoke 0 5 true (Part.pcons_ 5))
    (splitPart spoke 0 5 false (Part.pcons_ 5)) = .disjoint := by
  decide +kernel

end MetaMathlibExt.FourColor
