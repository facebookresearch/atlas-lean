/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.Modes
public import Mathlib.Data.BitVec

/-!
# Randomized counter mode on bit strings

The prefix is the first counter, not its predecessor. The counter advances by addition modulo
`2 ^ b`; a plaintext block is combined with the keyed function's output by bitwise XOR, not by
modular addition. Messages are finite lists of whole blocks; no padding or length bound is needed
for decryption correctness. The keyed function has the same interface as in
`Cslib.Crypto.PRF.prfAdvantage`; no pseudorandomness assumption is needed here.

Boneh and Shoup, *A Graduate Course in Applied Cryptography*, v0.6, §5.4.2, use this zero-based
counter convention. Bellare, Desai, Jokipii and Rogaway, *A Concrete Security Treatment of
Symmetric Encryption* (FOCS 1997; full version, §5), call the randomized variant XOR and start
at the transmitted counter plus one.
-/

@[expose] public section

namespace Cslib.Crypto.Modes

/-- For any width `b`, block function `f`, initial `b`-bit counter `x` and list `m` of `b`-bit
blocks, XOR block `i` of `m` with `f (x + i mod 2^b)`, counting from zero. The empty list is
allowed. The counter is represented as a residue when calling the modular CTR keystream.

Sources: Boneh and Shoup, *A Graduate Course in Applied Cryptography*, v0.6, §5.4.2. -/
def ctrXorBlocks {b : ℕ} (f : BitVec b → BitVec b) (x : BitVec b) (m : List (BitVec b)) :
    List (BitVec b) :=
  let e : BitVec b ≃+* ZMod (2 ^ b) := BitVec.equivFin.trans (ZMod.finEquiv (2 ^ b))
  m.mapFinIdx fun i a hi => a ^^^ keystream (f ∘ e.symm) (e x) (⟨i, hi⟩ : Fin m.length)

/-- For any `b`-bit block function `f`, initial word `x` and block list `m`, the modular
keystream in `ctrXorBlocks` gives the word-level rule `m[i] XOR f(x + i)` at each zero-based
index. Word addition wraps modulo `2^b`.

Sources: Boneh and Shoup, *A Graduate Course in Applied Cryptography*, v0.6, §5.4.2. -/
theorem ctrXorBlocks_eq_mapIdx {b : ℕ} (f : BitVec b → BitVec b) (x : BitVec b)
    (m : List (BitVec b)) :
    ctrXorBlocks f x m = m.mapIdx (fun i a => a ^^^ f (x + (i : BitVec b))) := by
  apply List.ext_getElem
  · simp [ctrXorBlocks]
  · intro i h₁ h₂
    simp only [ctrXorBlocks, List.getElem_mapFinIdx, List.getElem_mapIdx, keystream,
      Function.comp_apply, map_add, RingEquiv.symm_apply_apply, map_natCast]

/-- For any width `b`, block function `f` and initial counter `x`, applying the CTR mask twice
with the same `f` and `x` recovers every block list, even when the counter wraps.

Sources: Derived here from the XOR decryption rule in Boneh and Shoup, *A Graduate Course in
Applied Cryptography*, v0.6, §5.4.2. -/
theorem ctrXorBlocks_involutive {b : ℕ} (f : BitVec b → BitVec b) (x : BitVec b) :
    Function.Involutive (ctrXorBlocks f x) := by
  intro m
  simp only [ctrXorBlocks_eq_mapIdx]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [BitVec.xor_assoc]

/-- **Randomized counter (CTR) mode.** For a finite nonempty key type `K`, width `b` and keyed
function `F` on `b`-bit words, generate a uniform key. To encrypt a finite block list `m` under
`k`, sample a uniform `b`-bit word `x` and output `x` followed by the list with block `i` equal
to `m[i] XOR F(k, x + i mod 2^b)` for `0 ≤ i < m.length`. Decryption keeps the prefix as the
initial counter and applies the same mask to the body, returning the resulting message.

Sources: Boneh and Shoup, *A Graduate Course in Applied Cryptography*, v0.6, §5.4.2; compare
Bellare, Desai, Jokipii and Rogaway, *A Concrete Security Treatment of Symmetric Encryption*,
FOCS 1997 (full version, §5, randomized XOR scheme with first offset one rather than zero). -/
noncomputable def randomizedCtr {K : Type*} [Fintype K] [Nonempty K] {b : ℕ}
    (F : K → BitVec b → BitVec b) :
    Framework.SymmEncScheme (List (BitVec b)) K (BitVec b × List (BitVec b)) where
  gen := Cslib.Probability.PMF.uniformOfFintype K
  enc k m := (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ b))).map fun r =>
    (BitVec.ofFin r, ctrXorBlocks (F k) (BitVec.ofFin r) m)
  dec k c := some (ctrXorBlocks (F k) c.1 c.2)

/-- For any finite nonempty key type, width, keyed block function, key and message, the counter
prefix of a randomized CTR ciphertext, read as an integer in `[0, 2^b)`, is uniform.

Sources: Derived here from uniform counter sampling in Boneh and Shoup, *A Graduate Course in
Applied Cryptography*, v0.6, §5.4.2. -/
theorem randomizedCtr_counter_uniform {K : Type*} [Fintype K] [Nonempty K] {b : ℕ}
    (F : K → BitVec b → BitVec b) (k : K) (m : List (BitVec b)) :
    (((randomizedCtr F).enc k m).map fun c => c.1.toFin) =
      Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ b)) := by
  change ((Cslib.Probability.PMF.uniformOfFintype _).map _).map _ = _
  rw [PMF.map_comp]
  exact PMF.map_id _

/-- For a finite nonempty key type, any width and keyed block function, fixed key `k` and message
`m`, the ciphertext `(x, c)` has positive probability exactly when its body `c` is `m` masked
with the keystream starting at `x`.

Sources: Derived here from the encryption rule in Boneh and Shoup, *A Graduate Course in Applied
Cryptography*, v0.6, §5.4.2. -/
theorem mem_support_randomizedCtr_enc_iff {K : Type*} [Fintype K] [Nonempty K] {b : ℕ}
    (F : K → BitVec b → BitVec b) (k : K) (m : List (BitVec b)) (x : BitVec b)
    (c : List (BitVec b)) :
    (x, c) ∈ ((randomizedCtr F).enc k m).support ↔ c = ctrXorBlocks (F k) x m := by
  change (_, _) ∈ ((Cslib.Probability.PMF.uniformOfFintype _).map _).support ↔ _
  rw [PMF.mem_support_map_iff]
  constructor
  · rintro ⟨r, -, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rfl
  · rintro rfl
    exact ⟨x.toFin, (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).2
      (Finset.mem_univ _), rfl⟩

/-- For any finite nonempty key type `K`, width `b` and keyed function `F` on `b`-bit words,
decryption under each generated key returns the original message for every ciphertext in its
encryption support, for lists of any length. This asserts correctness, not security.

Sources: Derived here from the decryption rule in Boneh and Shoup, *A Graduate Course in Applied
Cryptography*, v0.6, §5.4.2. -/
theorem randomizedCtr_correct {K : Type*} [Fintype K] [Nonempty K] {b : ℕ}
    (F : K → BitVec b → BitVec b) : (randomizedCtr F).Correct := by
  intro k _ m ⟨x, c⟩ hc
  obtain rfl := (mem_support_randomizedCtr_enc_iff F k m x c).1 hc
  exact congrArg some (ctrXorBlocks_involutive (F k) x m)

end Cslib.Crypto.Modes
