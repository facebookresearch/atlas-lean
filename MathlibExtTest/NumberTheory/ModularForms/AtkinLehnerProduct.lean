/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.AtkinLehnerProduct

/-! Tests for `MathlibExt.NumberTheory.ModularForms.AtkinLehnerProduct`. -/

open CongruenceSubgroup ModularForm Matrix

namespace MathlibExtTest.AtkinLehnerProduct

variable {N : ℕ} [NeZero N]

-- Given also a datum `W` at `q₁ q₂`, `W₁ W₂ = γ W` for some `γ ∈ Γ₀(N)`.
example {q₁ q₂ : ℕ} (W₁ : AtkinLehnerDatum N q₁) (W₂ : AtkinLehnerDatum N q₂)
    (W : AtkinLehnerDatum N (q₁ * q₂)) :
    ∃ γ ∈ Gamma0 N, W₁.alGL * W₂.alGL = SpecialLinearGroup.mapGL ℝ γ * W.alGL :=
  W₁.exists_alGL_mul_alGL_eq W₂ W

-- The slashes compose on cusp forms of any weight, given also a datum `W` at `q₁ q₂`.
example {k : ℤ} {q₁ q₂ : ℕ} (W₁ : AtkinLehnerDatum N q₁) (W₂ : AtkinLehnerDatum N q₂)
    (W : AtkinLehnerDatum N (q₁ * q₂)) (f : CuspForm (Gamma0 N) k) :
    alSlash W₂ k (alSlash W₁ k ⇑f) = alSlash W k ⇑f :=
  CuspForm.alSlash_alSlash_eq W₁ W₂ W f

-- A datum at `q = N` gives the Fricke operator, and one at `q = 1` the identity.
example {k : ℤ} (W : AtkinLehnerDatum N N) (W' : AtkinLehnerDatum N 1)
    (f : CuspForm (Gamma0 N) k) :
    alSlash W k ⇑f = ⇑(CuspForm.fricke N k f) ∧ alSlash W' k ⇑f = ⇑f :=
  ⟨CuspForm.alSlash_eq_fricke W f, CuspForm.alSlash_eq_self_of_one W' f⟩

-- A concrete product at level six: data at `2`, `3` and `2 * 3`.
example : ∃ γ ∈ Gamma0 6,
    (⟨3, rfl, 2, 1, by norm_num⟩ : AtkinLehnerDatum 6 2).alGL *
        (⟨2, rfl, 1, 1, by norm_num⟩ : AtkinLehnerDatum 6 3).alGL =
      SpecialLinearGroup.mapGL ℝ γ *
        (⟨1, rfl, 1, 5, by norm_num⟩ : AtkinLehnerDatum 6 (2 * 3)).alGL :=
  AtkinLehnerDatum.exists_alGL_mul_alGL_eq _ _ _

end MathlibExtTest.AtkinLehnerProduct
