/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.IdentityByDescent
import Mathlib.Tactic.NormNum

/-!
# Tests for identity by descent

The example specializes `WantedExt.Biology.IdentityByDescentWanted.identityByDescent_eq`
to `N = 2`, `μ = 1/16`, and `ν = 1/4`, and checks zero, positive, and negative displacements
for every bounded, even solution satisfying the nearest-neighbour and origin equations.

Source: R. Durrett, *Probability Models for DNA Sequence Evolution*, second edition,
Springer, New York (2008), Chapter 5, Section 5.1, Theorem 5.1 and equations (5.1)–(5.6),
pp. 162–163, https://doi.org/10.1007/978-0-387-78168-6.
-/

namespace DomainsTest.Biology.IdentityByDescent

example (φ : ℤ → ℝ) (hbounded : Bornology.IsBounded (Set.range φ))
    (hsymm : ∀ x : ℤ, φ (-x) = φ x)
    (hstep : ∀ x : ℤ, x ≠ 0 →
      φ x = (1 / 4) * φ (x - 1) + (1 - 2 * (1 / 16) - 2 * (1 / 4)) * φ x +
        (1 / 4) * φ (x + 1))
    (horigin : (7 / 8) * φ 0 - (1 / 2) * φ 1 = 1 / 4) :
    φ 0 = 2 / 5 ∧ φ 3 = 1 / 20 ∧ φ (-2) = 1 / 10 := by
  have h := WantedExt.Biology.IdentityByDescentWanted.identityByDescent_eq
    2 (1 / 16) (1 / 4) φ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hbounded hsymm hstep (by norm_num; exact horigin)
  have hsqrt : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hzero := h 0
  have hpositive := h 3
  have hnegative := h (-2)
  norm_num [hsqrt] at hzero hpositive hnegative
  exact ⟨hzero, hpositive, hnegative⟩

end DomainsTest.Biology.IdentityByDescent
