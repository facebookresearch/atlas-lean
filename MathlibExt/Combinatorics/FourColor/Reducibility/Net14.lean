/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.ConvNet

/-!
# Conversion network for rings of size 14

The Beneš network converting base-3 trace sets on rings of size 14 to the packed layout,
computed at elaboration time by `conv_net%` (see `ConvNet`).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

set_option maxRecDepth 100000 in
/-- Conversion network for rings of size 14. -/
def net14 : List (ℕ × ℕ) := conv_net% 14

end MetaMathlibExt.FourColor
