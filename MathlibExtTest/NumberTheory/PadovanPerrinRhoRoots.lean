/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PadovanPerrinRhoRoots

open MetaMathlibExt Polynomial

-- The initial zero moment is needed when the finite solution expansion has n-m below the order.
example (k₁ k₂ : ℂ) (hk₂ : k₂ ≠ 0)
    (hsep : (X ^ 3 - C k₁ * X - C k₂).Separable) :
    ((X ^ 3 - C k₁ * X - C k₂).roots.map fun x =>
      1 / (derivative (X ^ 3 - C k₁ * X - C k₂)).eval x).sum = 0 := by
  have h := padovanPerrinRho_eq_sum_roots_of_pos k₁ k₂ 1 2 (by decide) (by decide)
    hk₂ (by simpa using hsep) 1 (by decide)
  rw [padovanPerrinRho_of_lt k₁ k₂ 1 2 1 (by decide)] at h
  simpa using h.symm

-- The first nonzero root moment is exactly one.
example (k₁ k₂ : ℂ) (hk₂ : k₂ ≠ 0)
    (hsep : (X ^ 3 - C k₁ * X - C k₂).Separable) :
    ((X ^ 3 - C k₁ * X - C k₂).roots.map fun x =>
      x ^ 2 / (derivative (X ^ 3 - C k₁ * X - C k₂)).eval x).sum = 1 := by
  have h := padovanPerrinRho_eq_sum_roots k₁ k₂ 1 2 (by decide) (by decide)
    hk₂ (by simpa using hsep) 3 (by decide)
  rw [padovanPerrinRho_self k₁ k₂ 1 2 (by decide)] at h
  simpa using h.symm

#print axioms padovanPerrinRho_eq_sum_roots
