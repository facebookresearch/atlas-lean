/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.SeparableOfGeometricallyReduced

#check @Algebra.not_isReduced_tensorProduct_of_not_separable
#check @Algebra.IsSeparable.of_isGeometricallyReduced

-- A geometrically reduced algebraic extension is separable.
example {k L : Type*} [Field k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
    [Algebra.IsGeometricallyReduced k L] : Algebra.IsSeparable k L :=
  Algebra.IsSeparable.of_isGeometricallyReduced
