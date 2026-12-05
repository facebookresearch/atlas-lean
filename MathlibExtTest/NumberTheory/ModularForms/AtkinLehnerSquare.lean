/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSquare

open CongruenceSubgroup ModularForm

#check @ModularForm.AtkinLehnerDatum.sqSL
#check @ModularForm.AtkinLehnerDatum.sqSL_mem
#check @ModularForm.AtkinLehnerDatum.alGL_mul_alGL

-- Data exist for `q ∥ N`: here `q = 2`, `N = 6`.
example : Nonempty (AtkinLehnerDatum 6 2) :=
  AtkinLehnerDatum.nonempty_of_dvd_of_coprime (by norm_num) (by norm_num)

-- For `N = 6`, `q = 2`, `R = 3`, `a = 2`, `b = 1` (`2 · 2 - 3 · 1 = 1`), `γ₀` lies in `Γ₀(6)`.
example : (⟨3, rfl, 2, 1, by norm_num⟩ : AtkinLehnerDatum 6 2).sqSL ∈ Gamma0 6 :=
  AtkinLehnerDatum.sqSL_mem _
