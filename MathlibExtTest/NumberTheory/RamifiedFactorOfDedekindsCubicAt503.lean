/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RamifiedFactorOfDedekindsCubicAt503

open MetaMathlibExt Polynomial NumberField

example {K : Type*} [Field K] [NumberField K] (γ : 𝓞 K)
    (M : minpoly ℤ γ = (X : ℤ[X]) ^ 3 - X ^ 2 - 2 * X - 8)
    (B : (Algebra.adjoin ℤ {γ}).toSubmodule.toAddSubgroup.index = 2) :
    (Ideal.span ({(503 : 𝓞 K), γ - 354} : Set (𝓞 K))).IsMaximal :=
  (dedekind_cubic_prime_ideals_at_503 γ M B).2.1

example : ∃! x : ZMod (503 ^ 4), x ^ 3 - x ^ 2 - 2 * x - 8 = 0 :=
  dedekind_cubic_scalar_roots_at_503.2.1 4 (by decide)

example : ((170313 : ZMod (503 ^ 2)) ^ 3 - 170313 ^ 2 - 2 * 170313 - 8) = 0 :=
  (dedekind_cubic_scalar_roots_at_503.2.2 _).mpr rfl
