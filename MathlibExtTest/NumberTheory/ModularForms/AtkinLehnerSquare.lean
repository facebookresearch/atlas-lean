/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSquare

open CongruenceSubgroup ModularForm

#check @CuspForm.IsGamma0Newform.alSqSL
#check @CuspForm.IsGamma0Newform.alSqSL_mem
#check @CuspForm.IsGamma0Newform.alGL_mul_alGL

-- Data exist for `q ∥ N`: here `q = 2`, `N = 6`.
example : Nonempty (AtkinLehnerDatum 6 2) :=
  AtkinLehnerDatum.nonempty_of_dvd_of_coprime (by norm_num) (by norm_num)

-- For `N = 6`, `p = 2`, `M = 3`, `a = 2`, `b = 1` (`2 · 2 - 3 · 1 = 1`), `γ₀` lies in `Γ₀(6)`.
example : CuspForm.IsGamma0Newform.alSqSL
    (⟨3, rfl, 2, 1, by norm_num⟩ : AtkinLehnerDatum 6 2) ∈ Gamma0 6 :=
  CuspForm.IsGamma0Newform.alSqSL_mem _
