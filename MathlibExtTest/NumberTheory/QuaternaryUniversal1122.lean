/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuaternaryUniversal1122

open MetaMathlibExt

example : ∃ a b c d : ℤ, 7 = a ^ 2 + b ^ 2 + 2 * c ^ 2 + 2 * d ^ 2 :=
  quaternary_universal_1122 7
