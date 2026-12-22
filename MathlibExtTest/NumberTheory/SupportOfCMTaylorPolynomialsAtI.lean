/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SupportOfCMTaylorPolynomialsAtI

import Mathlib

open Polynomial

example : ∃ P : ℕ → ℤ[X], P 0 = 1 ∧ P 1 = C (-4) * X ∧ ∀ n j, 5 ∣ (P (n + 2)).coeff j := by
  obtain ⟨P, _, z, o, _, _, _, _, _, _, h, _⟩ :=
    MetaMathlibExt.support_of_cm_taylor_polynomials_at_i
  exact ⟨P, z, o, h⟩
