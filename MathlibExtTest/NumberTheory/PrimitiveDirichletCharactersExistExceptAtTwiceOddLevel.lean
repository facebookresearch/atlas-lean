/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitiveDirichletCharactersExistExceptAtTwiceOddLevel

open DirichletCharacter MetaMathlibExt

example : ¬∃ χ : DirichletCharacter ℂ 18, χ.IsPrimitive := by
  rw [(primitive_dirichlet_characters_exist_except_at_twice_odd_level 18 (by decide)).2.2]
  decide
