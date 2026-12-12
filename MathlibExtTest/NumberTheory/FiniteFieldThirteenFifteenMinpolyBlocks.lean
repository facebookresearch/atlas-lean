/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteFieldThirteenFifteenMinpolyBlocks

open MetaMathlibExt

example (E : Type*) [Field E] [Finite E] [Algebra (ZMod 3) E] (a : E) (h : IsPrimitiveRoot a 13) :
    minpoly (ZMod 3) (a ^ 11) = minpoly (ZMod 3) (a ^ 7) :=
  finite_field_thirteen_fifteen_minpoly_blocks.1 E a h 11
