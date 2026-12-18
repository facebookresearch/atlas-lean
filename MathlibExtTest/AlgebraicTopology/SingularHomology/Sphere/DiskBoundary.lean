/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.DiskBoundary

/-! # Disk-boundary pairs: the actual inclusion and exceptional degrees -/

open CategoryTheory ZeroObject AlgebraicTopology

example (n : ℕ) : (diskBoundaryPair n).map = TopCat.diskBoundaryInclusion n := rfl

private noncomputable abbrev H (k : ℤ) (n : ℕ) :=
  (relativeSingularHomologyIntFunctor _ (AddCommGrpCat.of ℤ) k).obj (diskBoundaryPair n)

-- Including the empty-boundary case in dimension zero.
noncomputable example (n : ℕ) : H n n ≅ AddCommGrpCat.of ℤ := by
  simpa using diskBoundaryIntegralHomologyIso n n

noncomputable example : H 0 0 ≅ AddCommGrpCat.of ℤ := diskBoundaryIntegralHomologyIso 0 0

-- Even when the boundary is disconnected, relative degree zero vanishes.
noncomputable example : H 0 1 ≅ 0 := diskBoundaryIntegralHomologyIso 1 0

noncomputable example : H 2 1 ≅ 0 := diskBoundaryIntegralHomologyIso 1 2

noncomputable example : H (-1) 0 ≅ 0 := diskBoundaryIntegralHomologyIso 0 (-1)
