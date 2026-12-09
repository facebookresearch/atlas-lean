/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.RandomIVStream

/-! # Regression tests for random-IV stream encryption and its malleability -/

namespace Cslib.Crypto.ModesTests

open Cslib.Crypto.Framework Cslib.Crypto.Modes MetaMathlibExt.ComplexityTheory

/- A toy keystream for one-bit keys and two-bit IVs: bit `i` is the key XOR bit `i mod 2` of the
IV. Its keystream for a length is a prefix of its keystream for any longer length. -/
private def toyKs (k : Bool) (iv : List.Vector Bool 2) (ℓ : ℕ) : List.Vector Bool ℓ :=
  List.Vector.ofFn fun i => k ^^ iv.get ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

private def iv₀ : List.Vector Bool 2 := ⟨[true, false], rfl⟩

private noncomputable def toy := randomIVStream 2 (PMF.pure true) toyKs

/- The keystream is `[false, true, false]`, so the ciphertext of `[true, true, false]` is the IV
followed by `[true, false, false]`. -/
example : ivStreamEnc toyKs true iv₀ [true, true, false] = [true, false, true, false, false] := by
  decide

/- Masking the body with a longer mask: the last bit of the mask is ignored, and the result is the
encryption of `[true, true, false] ⊕ [true, false, true] = [false, true, true]` with the same IV. -/
example : maskBody 2 (ivStreamEnc toyKs true iv₀ [true, true, false], [true, false, true, true]) =
    ivStreamEnc toyKs true iv₀ [false, true, true] := by
  decide

example : toy.dec true
    (maskBody 2 (ivStreamEnc toyKs true iv₀ [true, true, false], [true, false, true, true])) =
      some [false, true, true] := by
  decide

/- Decryption fails on a ciphertext shorter than the IV, and recovers the empty message from the IV
alone. -/
example : toy.dec true [true] = none := by decide

example : toy.dec true [true, false] = some [] := by decide

example : toy.Correct := correct_randomIVStream toyKs (PMF.pure true)

example : ivStreamEnc toyKs true iv₀ [true] ∈ (toy.enc true [true]).support :=
  ivStreamEnc_mem_support toyKs (PMF.pure true) true iv₀ [true]

/- The mask must be at least as long as the message. For a keystream whose keystream for one
length is no prefix of its keystream for a longer one, a one-bit mask on a two-bit message gives
neither the encryption of `m ⊕ Δ` nor a ciphertext that decrypts to it. -/
private def lengthKs (_ : Bool) (_ : List.Vector Bool 2) (ℓ : ℕ) : List.Vector Bool ℓ :=
  List.Vector.replicate ℓ (ℓ == 2)

example : maskBody 2 (ivStreamEnc lengthKs true iv₀ [false, false], [false]) ≠
    ivStreamEnc lengthKs true iv₀ (List.zipWith xor [false, false] [false]) := by
  decide

example : (randomIVStream 2 (PMF.pure true) lengthKs).dec true
    (maskBody 2 (ivStreamEnc lengthKs true iv₀ [false, false], [false])) ≠
      some (List.zipWith xor [false, false] [false]) := by
  decide

/- The adversary's decryption query differs from the challenge ciphertext. -/
example : maskBody 2 (ivStreamEnc toyKs true iv₀ [true], flipFirst [true].length) ≠
    ivStreamEnc toyKs true iv₀ [true] := by
  decide

/- On the toy scheme, the one-query adversary with the challenge messages `[false]` and `[true]`
wins the CCA experiment with probability `1`. -/
example : (bitFlipAdversary 2 [false] [true] (PMF.pure ())).QueryBounded 1 :=
  ((randomIVStream_malleable 2 (PMF.pure true) toyKs).2.2 [false] [true] rfl (by decide)).1

example : ccaGame toy (bitFlipAdversary 2 [false] [true] (PMF.pure ())) = PMF.pure true :=
  ((randomIVStream_malleable 2 (PMF.pure true) toyKs).2.2 [false] [true] rfl (by decide)).2.1

example : ccaAdvantage toy (bitFlipAdversary 2 [false, true] [true, true] (PMF.pure ())) = 1 / 2 :=
  ((randomIVStream_malleable 2 (PMF.pure true) toyKs).2.2 [false, true] [true, true] rfl
    (by decide)).2.2

/- The guess of the adversary in each world of the experiment is the challenge bit. -/
example (b : Bool) :
    ccaExp toy (bitFlipAdversary 2 [false] [true] (PMF.pure ())) b = PMF.pure b :=
  ccaExp_bitFlipAdversary (m₀ := [false]) (m₁ := [true]) toyKs (PMF.pure true) rfl (by decide)
    _ b

/- The transformation for two-bit IVs is computable in polynomial time. -/
example : IsPolyTime (maskBody 2) := (randomIVStream_malleable 2 (PMF.pure true) toyKs).2.1

/- With no IV and the all-zero keystream, the scheme sends `m` to `m`. -/
private def zeroKs (_ : Unit) (_ : List.Vector Bool 0) (ℓ : ℕ) : List.Vector Bool ℓ :=
  List.Vector.replicate ℓ false

example : ivStreamEnc zeroKs () ⟨[], rfl⟩ [true, false, true] = [true, false, true] := by decide

/- Over bit strings of any length, the experiment does not restrict the challenge lengths: the
adversary that makes no query, challenges with `[]` and `[true]` and reads the length of the
challenge ciphertext wins with probability `1`. -/
private noncomputable def lengthTest : CCAAdversary (List Bool) (List Bool) Unit where
  coins := PMF.pure ()
  run _ := .pure (([], [true]), fun c => .pure (decide (2 < c.length)))

example : lengthTest.QueryBounded 0 := fun _ _ => trivial

private theorem ccaExp_lengthTest (b : Bool) : ccaExp toy lengthTest b = PMF.pure b := by
  cases b <;> simp [ccaExp, lengthTest, toy, randomIVStream, PMF.bind_map, Function.comp_def,
    length_ivStreamEnc]

example : ccaAdvantage toy lengthTest = 1 / 2 := by
  rw [ccaAdvantage_eq, ccaExp_lengthTest, ccaExp_lengthTest]
  norm_num [advantage]

/- The scheme on one-bit messages: every ciphertext has three bits, so the length test learns
nothing, while the bit-flip adversary still wins. -/
private noncomputable def toyFixed := randomIVStreamFixed 2 1 (PMF.pure true) toyKs

private def bit (x : Bool) : List.Vector Bool 1 := ⟨[x], rfl⟩

example : toyFixed.Correct := correct_randomIVStreamFixed toyKs 1 (PMF.pure true)

example : toyFixed.dec true (ivStreamEnc toyKs true iv₀ [true]) = some (bit true) := by decide

-- A ciphertext whose body does not have one bit decrypts to nothing.
example : toyFixed.dec true (ivStreamEnc toyKs true iv₀ [true, true]) = none := by decide

private noncomputable def lengthTestFixed : CCAAdversary (List.Vector Bool 1) (List Bool) Unit where
  coins := PMF.pure ()
  run _ := .pure ((bit false, bit true), fun c => .pure (decide (2 < c.length)))

private theorem ccaExp_lengthTestFixed (b : Bool) :
    ccaExp toyFixed lengthTestFixed b = PMF.pure true := by
  cases b <;> simp [ccaExp, lengthTestFixed, toyFixed, randomIVStreamFixed, randomIVStream,
    PMF.bind_map, Function.comp_def, length_ivStreamEnc, bit]

example : ccaAdvantage toyFixed lengthTestFixed = 0 := by
  rw [ccaAdvantage_eq, ccaExp_lengthTestFixed, ccaExp_lengthTestFixed]
  simp [advantage]

example : (bitFlipAdversaryFixed 2 1 (bit false) (bit true) (PMF.pure ())).QueryBounded 1 :=
  queryBounded_bitFlipAdversaryFixed 2 1 _ _ _

example (b : Bool) :
    ccaExp toyFixed (bitFlipAdversaryFixed 2 1 (bit false) (bit true) (PMF.pure ())) b =
      PMF.pure b :=
  ccaExp_bitFlipAdversaryFixed toyKs (PMF.pure true) (by decide) _ b

example : ccaAdvantage toyFixed (bitFlipAdversaryFixed 2 1 (bit false) (bit true) (PMF.pure ())) =
    1 / 2 :=
  ccaAdvantage_bitFlipAdversaryFixed toyKs (PMF.pure true) (by decide) _

/- The family of toy schemes on `(s + 1)`-bit messages is not polynomial-query CCA secure. -/
example : ¬ PolyQueryCCASecure (fun s => randomIVStreamFixed 2 (s + 1) (PMF.pure true) toyKs)
    (fun _ => Unit) :=
  not_polyQueryCCASecure_randomIVStreamFixed (K := fun _ => Bool) (fun _ => 2) (fun s => s + 1)
    (fun _ => Nat.succ_pos _) (fun _ => PMF.pure true) (fun _ => toyKs) _

end Cslib.Crypto.ModesTests
