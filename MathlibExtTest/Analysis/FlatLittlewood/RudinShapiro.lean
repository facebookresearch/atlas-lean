/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.FlatLittlewood.RudinShapiro

open MathlibExt.Analysis.FlatLittlewood

-- `P_2 = 1 + z + z^2 - z^3` and `Q_2 = 1 + z - z^2 + z^3`.
example : (List.range 4).map (rsP 2) = [1, 1, 1, -1] := by decide

example : (List.range 4).map (rsQ 2) = [1, 1, -1, 1] := by decide

-- Coefficients past the degree vanish.
example : rsP 2 4 = 0 ∧ rsQ 2 5 = 0 := by decide

-- The first eight terms of the infinite Rudin–Shapiro sequence.
example : (List.range 8).map rsSeq = [1, 1, 1, -1, 1, 1, -1, 1] := by decide
