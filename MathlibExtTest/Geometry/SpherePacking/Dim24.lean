/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim24.g.Basic

open MathlibExt.ImaginaryAxis MathlibExt.ThetaConstants MathlibExt.Geometry.SpherePacking.Dim24
open UpperHalfPlane
open scoped MatrixGroups

-- `S` maps `2i` to `i/2`.
example : ModularGroup.S • axisPt 2 two_pos = axisPt 2⁻¹ (inv_pos.2 two_pos) :=
  S_smul_axisPt two_pos

-- The `S`-transformation of the theta function `H₂`, pointwise.
example (z : ℍ) : H₂ (ModularGroup.S • z) = -((z : ℂ) ^ 2 * H₄ z) :=
  H₂_S_smul z

-- The sign conditions on the Laplace kernels of the 24-dimensional magic function: `A₂₄ < 0`
-- and `B₂₄ > 0` on `t > 0` [CKMRV, (4.1), (4.4)], and `B₂₄` exceeds its main term strictly for
-- `t ≥ 1` [CKMRV, Lemma A.3].
example : A₂₄ 1 < 0 := A₂₄_neg one_pos

example : 0 < B₂₄ 1 := B₂₄_pos one_pos

example : m₂₄ 1 < B₂₄ 1 := m₂₄_lt_B₂₄ le_rfl
