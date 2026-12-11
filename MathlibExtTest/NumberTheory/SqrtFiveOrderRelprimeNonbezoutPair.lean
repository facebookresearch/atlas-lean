/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SqrtFiveOrderRelprimeNonbezoutPair

open MetaMathlibExt

example : IsRelPrime (2 : Zsqrtd 5) ⟨1,1⟩ ∧ ¬IsCoprime (2 : Zsqrtd 5) ⟨1,1⟩ :=
  ⟨sqrt_five_order_relprime_nonbezout_pair.1,sqrt_five_order_relprime_nonbezout_pair.2.1⟩
