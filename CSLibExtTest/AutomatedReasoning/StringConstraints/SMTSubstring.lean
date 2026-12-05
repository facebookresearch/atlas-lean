/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.StringConstraints.SMTSubstring

/-! # Tests for SMT-LIB substring extraction -/

namespace Cslib.AutomatedReasoning.SMTLIB.UnicodeStrings

private def text : Word := [0x61, 0xe9, 0x1f642, 0x63, 0x2ffff]

-- Code points with different UTF-8 widths each occupy one position.
example : substr text 1 2 = [0xe9, 0x1f642] := by decide +kernel
example : substr text 2 10 = [0x1f642, 0x63, 0x2ffff] := by decide +kernel
example : substr text 4 1 = [0x2ffff] := by decide +kernel
example : substr text 0 2 = [0x61, 0xe9] := by decide +kernel

-- A negative offset is not clamped to zero, even if the requested span
-- would reach valid positions.
example : substr text (-1) 3 = [] := by decide +kernel
example : substr text 5 1 = [] := by decide +kernel
example : substr text 7 1 = [] := by decide +kernel
example : substr text 1 0 = [] := by decide +kernel
example : substr text 1 (-2) = [] := by decide +kernel
example : substr [] 0 1 = [] := by decide +kernel

example : strAt text 2 = [0x1f642] := by decide +kernel
example : strAt text 4 = [0x2ffff] := by decide +kernel
example : strAt text (-1) = [] := by decide +kernel
example : strAt text 5 = [] := by decide +kernel

-- Surrogate-range integers are ordinary code points in this theory.
example : substr [0xd800, 0x2ffff] 0 1 = [0xd800] := by decide +kernel

-- Inspect the actual bound and values: `Fin` literals alone can wrap.
example : (0xd800 : CodePoint).val = 0xd800 := rfl
example : (0x2ffff : CodePoint).val = 0x2ffff := rfl
example (c : CodePoint) : c.val < 0x30000 := c.isLt

end Cslib.AutomatedReasoning.SMTLIB.UnicodeStrings
