/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArtinLocalFactorPermutation
import Mathlib.Analysis.Complex.Basic

#print axioms MathlibExt.NumberTheory.artin_local_factor_permutation

open MathlibExt.NumberTheory

/-- The factor maps: complex conjugation on output `0`, the identity on output `1`. -/
noncomputable def testMaps : ∀ _ : Fin 2, ℂ ≃+* ℂ := ![starRingAut, RingEquiv.refl ℂ]

/-- Swap the two copies of `ℂ`, then conjugate output `0`. -/
noncomputable def testIso : (Fin 2 → ℂ) ≃+* (Fin 2 → ℂ) :=
  (RingEquiv.piCongrLeft' (fun _ : Fin 2 => ℂ) (Equiv.swap 0 1)).trans
    (RingEquiv.piCongrRight testMaps)

/-- Conjugation is not the identity. -/
example : testMaps 0 ≠ RingEquiv.refl ℂ := by
  intro h
  have := congrArg (fun e : ℂ ≃+* ℂ => e Complex.I) h
  simp [testMaps, Complex.ext_iff] at this
  norm_num at this

/-- The prescribed swap and maps satisfy the coordinate equation. -/
example (x : Fin 2 → ℂ) (j : Fin 2) : testIso x j = testMaps j (x (Equiv.swap 0 1 j)) := rfl

/-- Uniqueness recovers exactly the swap and the prescribed maps. -/
example (data : Σ σ : Fin 2 ≃ Fin 2, ∀ j, (fun _ : Fin 2 => ℂ) (σ j) ≃+* (fun _ : Fin 2 => ℂ) j)
    (h : ∀ (x : Fin 2 → ℂ) j, testIso x j = data.2 j (x (data.1 j))) :
    data = ⟨Equiv.swap 0 1, testMaps⟩ :=
  (artin_local_factor_permutation (fun _ : Fin 2 => ℂ) (fun _ : Fin 2 => ℂ) testIso).unique h
    (fun _ _ => rfl)
