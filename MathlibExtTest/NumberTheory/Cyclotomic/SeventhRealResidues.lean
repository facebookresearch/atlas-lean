/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Cyclotomic.SeventhRealResidues

example : ¬∃ x : ZMod 3, x^3+x^2-2*x-1=0 := fun h ↦ by
  have := (Polynomial.seventh_real_cubic_root_iff 3).1.mp h; omega
