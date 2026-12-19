/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.ComputerScience.DualRegevEncryption
import CSLibExt.Crypto.PublicKey.Lattice.HalfModulusBitDecoding
import Batteries.Tactic.Lint
import Mathlib.Tactic.NormNum

/-!
# Dual-Regev scheme tests

In dimension one modulo four, use the point mass on the signed errors `(-1, 1)`.
Check the syndrome of every generated key, encryption of a one under the zero public key,
and decryption at both rounding ties after subtracting a nonzero dot product.
-/

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.DualRegev
open scoped Matrix

example : ∃ S : PKEScheme Bool (Matrix (Fin 1) (Fin 1) (ZMod 4) × (Fin 1 → ZMod 4))
    (Fin 1 → Bool) ((Fin 1 → ZMod 4) × ZMod 4),
    (∀ kp ∈ S.gen.support, kp.1.2 = (fun i => ((kp.2 i).toNat : ZMod 4)) ᵥ* kp.1.1) ∧
    S.enc (0, 0) true = PMF.pure (fun _ => -1, 3) ∧
    S.dec (fun _ => true) (fun _ => 1, 2) = some true ∧
    S.dec (fun _ => true) (fun _ => 1, 0) = some false := by
  obtain ⟨S, hgen, henc, hdec⟩ := exists_scheme 2 1 1 1 (by decide) (by decide) (by decide)
    (PMF.pure (fun _ => -1, 1)) (by
      intro z hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact ⟨fun _ => (by decide : |(-1 : ℤ)| ≤ 1), by decide⟩)
  have hround := (Cslib.Crypto.PublicKey.Lattice.half_modulus_bit_decoding
    (ι := Fin 1) (w := 2) (by decide)).1
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro kp hkp
    rw [hgen, PMF.mem_support_bind_iff] at hkp
    obtain ⟨A, _, he⟩ := hkp
    obtain ⟨e, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    rfl
  · rw [henc]
    simp only [PMF.pure_map, Matrix.zero_mulVec, zero_dotProduct, zero_add, PMF.bind_const]
    norm_num [Bool.toNat]
  · simp only [hdec, hround, Bool.toNat_true, Nat.cast_one, dotProduct, Fin.sum_univ_one, one_mul]
    decide
  · simp only [hdec, hround, Bool.toNat_true, Nat.cast_one, dotProduct, Fin.sum_univ_one, one_mul]
    decide

#print axioms Cslib.Crypto.PublicKey.DualRegev.exists_scheme
#lint only unusedArguments in CSLibExt.ComputerScience.DualRegevEncryption
