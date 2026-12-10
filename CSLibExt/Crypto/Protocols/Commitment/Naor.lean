/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Crypto.Primitives.PRG.Defs
public import Cslib.Crypto.Protocols.Commitment.Scheme
public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Fintype.BigOperators

/-!
# Naor's bit commitment from a pseudorandom generator

`protocol G` pairs the honest receiver's mask distribution with a family of CSLib commitment
schemes indexed by the receiver's first message. The components can be passed separately to
`Cslib.Crypto.Protocols.Commitment.bindingGame`.

The construction takes a fixed-length CSLib `PRG.Generator`; it does not require a security
hypothesis. Hiding and binding are separate claims, not properties asserted by the construction.
The opening includes the claimed bit as well as the seed. Unlike the printed reveal stage, which
lists only the seed, verification checks the equation for the claimed bit rather than inferring
it. This also specifies verification when the mask is zero, for which the equations coincide.

## References

* Moni Naor, *Bit Commitment Using Pseudorandomness*, Journal of Cryptology 4(2),
  pp. 151–158 (1991), Section 3, “Bit-Commitment Protocol,” p. 154.
-/

public section

namespace Cslib.Crypto.Protocols.Commitment.Naor

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped ENNReal

variable {n : ℕ}

/-- **Naor's bit-commitment protocol** (Naor, Section 3, p. 154). Given a generator `G` from `n`
bits to `3 * n` bits, the first component samples the receiver's public mask `R` uniformly from
all `3 * n`-bit strings. For a fixed `R`, the second component gives a scheme that samples a
fresh uniform `n`-bit seed `s` independently of `R`. It produces the commitment `G s` for bit
`false` or `G s` XOR `R` for bit `true`, with opening seed `s`. The verifier takes the claimed
bit and seed and accepts exactly when recomputing the corresponding value gives the commitment.
For `n = 0` the mask, seed and commitment are all the unique empty string. -/
noncomputable def protocol (G : PRG.Generator (BitString n) (BitString (3 * n))) :
    PMF (BitString (3 * n)) × (BitString (3 * n) → Scheme Bool (BitString (3 * n)) (BitString n)) :=
  ⟨uniformOfFintype _, fun R =>
    let encode b (s : BitString n) : BitString (3 * n) :=
      if b then fun i => Bool.xor (G s i) (R i) else G s
    { commit := fun b => (uniformOfFintype (BitString n)).map fun s => (encode b s, s)
      verify := fun b c s => decide (c = encode b s)
      correct := fun b c s h => by
        rw [PMF.mem_support_map_iff] at h
        obtain ⟨s', -, hs⟩ := h
        obtain ⟨hc, rfl⟩ := Prod.mk.inj hs
        exact decide_eq_true hc.symm }⟩

/-- **Receiver mask probability.** For a generator from `n` bits to `3 * n` bits, each receiver
mask has probability `1 / 2^(3 * n)` under the honest receiver's distribution. -/
theorem receiver_apply (G : PRG.Generator (BitString n) (BitString (3 * n)))
    (R : BitString (3 * n)) : (protocol G).1 R = ((2 : ℝ≥0∞) ^ (3 * n))⁻¹ := by
  simp [protocol, uniformOfFintype_apply]

/-- **Commitment and opening probability.** For a fixed mask `R`, bit `b`, and generator from `n`
bits to `3 * n` bits, the pair `(c, s)` has probability `1 / 2^n` if `c` is the value for seed `s`
(`G s` on `false`, `G s` XOR `R` on `true`), and probability zero otherwise. -/
theorem commit_apply (G : PRG.Generator (BitString n) (BitString (3 * n)))
    (R : BitString (3 * n)) (b : Bool) (c : BitString (3 * n)) (s : BitString n) :
    ((protocol G).2 R).commit b (c, s) =
      if c = (if b then fun i => Bool.xor (G s i) (R i) else G s)
      then ((2 : ℝ≥0∞) ^ n)⁻¹ else 0 := by
  simp only [protocol, PMF.map_apply, Prod.mk.injEq]
  rw [tsum_eq_single s]
  · simp [uniformOfFintype_apply]
  · intro t ht
    simp [Ne.symm ht]

/-- **Opening verification.** For a generator from `n` bits to `3 * n` bits and a fixed mask
`R`, the claimed bit `b` and seed `s` open `c` exactly when `c = G s` for `b = false`, or
`c = G s` XOR `R` for `b = true`. -/
theorem accepts_iff (G : PRG.Generator (BitString n) (BitString (3 * n)))
    (R : BitString (3 * n)) (b : Bool) (c : BitString (3 * n)) (s : BitString n) :
    ((protocol G).2 R).Accepts b c s ↔
      c = (if b then fun i => Bool.xor (G s i) (R i) else G s) := by
  simp [protocol, Scheme.Accepts]

/-- **Unmasked commitment distribution.** For any mask `R` and a generator from `n` bits to
`3 * n` bits, the public commitment to `false`, with the seed discarded, has the generator's
output distribution on a uniform seed. -/
theorem commitmentDist_false (G : PRG.Generator (BitString n) (BitString (3 * n)))
    (R : BitString (3 * n)) : ((protocol G).2 R).commitmentDist false = G.outputDist := by
  simp [protocol, Scheme.commitmentDist, PRG.Generator.outputDist, PMF.map_comp, Function.comp_def]

end Cslib.Crypto.Protocols.Commitment.Naor
