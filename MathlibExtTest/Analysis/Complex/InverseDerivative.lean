/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.InverseDerivative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

open MathlibExt.Analysis.Complex.InverseDerivative

-- Halving inverts doubling on all of `ℂ`, so its derivative at `0` is `1 / 2`.
example : DifferentiableAt ℂ (fun w : ℂ => w / 2) 0 ∧
    deriv (fun w : ℂ => w / 2) 0 = 1 / 2 := by
  have h := differentiableAt_and_deriv_of_inverse (G := Set.univ) (H := Set.univ)
    (f := fun z : ℂ => 2 * z) (g := fun w : ℂ => w / 2) isOpen_univ isOpen_univ
    (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _) (fun w _ => by field_simp)
    (fun z _ => by field_simp) (Set.mem_univ 0) (by fun_prop)
    (by simp) (by fun_prop)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp
