/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EpsteinSeriesInvariance

open MetaMathlibExt UpperHalfPlane
open scoped MatrixGroups

#check @epsteinSeries_smul

-- Under `S = !![0, -1; 1, 0]`, the pair `(1, 0)` goes to `(0, 1)`.
example : latticeMap ModularGroup.S (1, 0) = (0, 1) := by
  simp [latticeMap, ModularGroup.S]

-- Under `T = !![1, 1; 0, 1]`, the pair `(m, n)` goes to `(m + n, n)`.
example (m n : ℤ) : latticeMap ModularGroup.T (m, n) = (m + n, n) := by
  simp [latticeMap, ModularGroup.T]

-- `Z(w + 1, s) = Z(w, s)` and `Z(-1/w, s) = Z(w, s)`.
example (w : ℍ) (s : ℂ) :
    epsteinSeries ((ModularGroup.T • w : ℍ) : ℂ) s = epsteinSeries (w : ℂ) s :=
  epsteinSeries_smul ModularGroup.T w s

example (w : ℍ) (s : ℂ) :
    epsteinSeries ((ModularGroup.S • w : ℍ) : ℂ) s = epsteinSeries (w : ℂ) s :=
  epsteinSeries_smul ModularGroup.S w s
