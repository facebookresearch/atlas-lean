/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.PeriodicAffineRecurrence
import Mathlib.Data.Int.Basic

namespace ControlTheory

private def negMap : ℤ →+ ℤ where
  toFun x := -x
  map_zero' := by simp
  map_add' := neg_add

private def linearPart (n : ℕ) : ℤ →+ ℤ :=
  if n % 2 = 0 then negMap else AddMonoidHom.id ℤ

private def forcing (n : ℕ) : ℤ := if n % 2 = 0 then 1 else 3

private theorem linearPart_periodic (n : ℕ) : linearPart (n + 2) = linearPart n := by
  unfold linearPart
  rw [show (n + 2) % 2 = n % 2 by omega]

private theorem forcing_periodic (n : ℕ) : forcing (n + 2) = forcing n := by
  unfold forcing
  rw [show (n + 2) % 2 = n % 2 by omega]

-- The two steps take 2 to -1, then back to 2.
example (n : ℕ) : periodicAffineRun linearPart forcing 2 (n + 2) =
    periodicAffineRun linearPart forcing 2 n :=
  (periodicAffineRun_periodic_iff_return linearPart forcing 2
    linearPart_periodic forcing_periodic 2).mpr (by decide) n

-- A unit drift cannot be canceled by the identity homogeneous period map.
example : ¬ ∃ x : ℤ, ∀ n, periodicAffineRun (fun _ ↦ AddMonoidHom.id ℤ) (fun _ ↦ 1) x (n + 1) =
    periodicAffineRun (fun _ ↦ AddMonoidHom.id ℤ) (fun _ ↦ 1) x n := by
  rintro ⟨x, h⟩
  have h0 := h 0
  change x + 1 = x at h0
  omega

-- With zero drift and identity homogeneous response, every translation repeats.
example (z : ℤ) : ∀ n, periodicAffineRun (fun _ ↦ AddMonoidHom.id ℤ) (fun _ ↦ 0) z (n + 1) =
    periodicAffineRun (fun _ ↦ AddMonoidHom.id ℤ) (fun _ ↦ 0) z n := by
  have base : ∀ n,
      periodicAffineRun (fun _ ↦ AddMonoidHom.id ℤ) (fun _ ↦ 0) (0 : ℤ) (n + 1) =
        periodicAffineRun (fun _ ↦ AddMonoidHom.id ℤ) (fun _ ↦ 0) 0 n := by
    intro n
    change periodicAffineRun (fun _ ↦ AddMonoidHom.id ℤ) (fun _ ↦ 0) 0 n + 0 = _
    exact add_zero _
  have fixed : affinePeriodMap (fun _ ↦ AddMonoidHom.id ℤ) 1 z = z := by
    change z + 0 = z
    exact add_zero z
  simpa only [zero_add] using
    (periodicAffineRun_add_periodic_iff (fun _ ↦ AddMonoidHom.id ℤ) (fun _ ↦ 0)
      1 (fun _ ↦ rfl) (fun _ ↦ rfl) base z).mpr fixed

end ControlTheory
