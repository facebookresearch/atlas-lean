/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Norm383IsNotRepresentedByThePellFormOf733

open MetaMathlibExt

example (x y : ℤ) : x ^ 2 - 733 * y ^ 2 ≠ 383 :=
  fun h ↦ norm_383_is_not_represented_by_the_pell_form_of_733.1 ⟨x,y,h⟩
