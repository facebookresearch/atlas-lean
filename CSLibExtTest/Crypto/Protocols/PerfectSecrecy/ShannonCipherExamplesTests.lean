/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.PerfectSecrecy.ShannonCipherExamples
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Defs

/-!
# Tests for the Shannon cipher examples

Concrete encryptions and decryptions under the three ciphers, the three results at sample
parameters, and boundary cases outside the hypotheses of `shannon_cipher_examples`, where the
substitution cipher is perfectly secret: words of length one, and a one-letter alphabet.
-/

namespace Cslib.Crypto.Protocols.PerfectSecrecy

open Cslib.Probability.PMF

/-! ### The additive one-time pad -/

-- A shift by 3 on `ZMod 26` (Caesar's cipher).
example : (additiveOTP (ZMod 26)).enc 3 7 = PMF.pure 10 := rfl

example : (additiveOTP (ZMod 26)).dec 3 10 = 7 := rfl

example : (additiveOTP (ZMod 26)).PerfectlySecret := shannon_cipher_examples.1 _

/-! ### The variable-length one-time pad -/

-- The key `101` masks the message `11` with its first two bits, `10`.
example : (variableLengthOTP 3).enc ⟨[true, false, true], rfl⟩ ⟨[true, true], by decide⟩ =
    PMF.pure ⟨[false, true], by decide⟩ := rfl

example : (variableLengthOTP 3).dec ⟨[true, false, true], rfl⟩ ⟨[false, true], by decide⟩ =
    ⟨[true, true], by decide⟩ := rfl

-- With one-bit keys, every key keeps the empty message empty and the message `0` of length one.
example : ∀ k : List.Vector Bool 1,
    (xorPrefix k ⟨[], by decide⟩).1 = [] ∧ (xorPrefix k ⟨[false], by decide⟩).1.length = 1 := by
  decide

example : (variableLengthOTP 0).PerfectlySecret := (shannon_cipher_examples.{0}.2.1 0).mpr rfl

example : ¬ (variableLengthOTP 1).PerfectlySecret :=
  fun h => one_ne_zero ((shannon_cipher_examples.{0}.2.1 1).mp h)

/-! ### The substitution cipher -/

-- The swap of the two letters of `Bool` turns the word `10` into `01`.
example : (substitutionCipher Bool 2).enc (Equiv.swap true false) ![true, false] =
    PMF.pure ![false, true] := by
  refine congrArg PMF.pure (funext fun i => ?_)
  fin_cases i <;> rfl

example : ¬ (substitutionCipher Bool 2).PerfectlySecret :=
  shannon_cipher_examples.2.2 Bool 2 le_rfl

-- A 27-letter alphabet, as in Boneh and Shoup's example.
example : ¬ (substitutionCipher (Fin 27) 14).PerfectlySecret :=
  shannon_cipher_examples.2.2 (Fin 27) 14 (by norm_num)

-- Over a one-letter alphabet there is only one word, so the cipher is perfectly secret.
example (n : ℕ) : (substitutionCipher Unit n).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun m₀ m₁ => by
    rw [Subsingleton.elim m₀ m₁]

-- On words of length one, a uniform permutation sends each letter to a uniform letter, so the
-- cipher is perfectly secret: precomposing the key with a transposition is a bijection of keys.
example (α : Type) [Fintype α] [DecidableEq α] : (substitutionCipher α 1).PerfectlySecret := by
  refine (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun m₀ m₁ => ?_
  let σ := Equiv.mulRight (Equiv.swap (m₀ 0) (m₁ 0))
  change (uniformOfFintype (Equiv.Perm α)).bind (fun k => PMF.pure (k ∘ m₀)) =
    (uniformOfFintype (Equiv.Perm α)).bind (fun k => PMF.pure (k ∘ m₁))
  conv_rhs => rw [← uniformOfFintype_map_equiv σ, PMF.bind_map]
  congr 1
  funext k
  refine congrArg PMF.pure (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  simp [σ]

end Cslib.Crypto.Protocols.PerfectSecrecy
