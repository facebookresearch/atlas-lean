/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MinusTwentySixThreeClass

open MetaMathlibExt NumberField

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (hθ : θ ^ 2 = -26) : 3 ∣ classNumber K := by
  obtain ⟨_,_,_,_,_,_,_,hd⟩ := minus_twenty_six_class_order_three hK θ hθ
  exact hd
