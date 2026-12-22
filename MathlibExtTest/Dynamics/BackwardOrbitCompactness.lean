/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.BackwardOrbitCompactness

open Function

private def predStep (x : ℕ) : ℕ := x - 1

private theorem predStep_finite (x : ℕ) : Finite {y // predStep y = x} := by
  let encode (y : {y // predStep y = x}) : Fin (x + 2) :=
    ⟨y.val, by
      have hy := y.property
      change y.val - 1 = x at hy
      omega⟩
  exact Finite.of_injective encode (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))

private theorem predStep_deep (x : ℕ) : HasDeepPreimages predStep x := by
  intro n
  refine ⟨x + n, ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply]
    change predStep^[n] (x + n) = x
    exact ih

-- The carrier is infinite, and the fiber over zero contains two distinct states.
example (x : ℕ) : ∃ h : ℕ → ℕ, h 0 = x ∧ ∀ n, predStep (h (n + 1)) = h n :=
  (exists_backwardOrbit_iff_of_finite_fibers predStep (fun z _ ↦ predStep_finite z) x).mpr
    (predStep_deep x)

example : predStep 0 = predStep 1 := rfl

-- The existence of an orbit would give a one-step preimage that successor lacks.
example : ¬ ∃ h : ℕ → ℕ, h 0 = 0 ∧ ∀ n, Nat.succ (h (n + 1)) = h n := by
  rintro ⟨h, zero, step⟩
  have deep := hasDeepPreimages_of_backwardOrbit Nat.succ h step
  rw [zero] at deep
  obtain ⟨z, hz⟩ := deep 1
  change z + 1 = 0 at hz
  omega
