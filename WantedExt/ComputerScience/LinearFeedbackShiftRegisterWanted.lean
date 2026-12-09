/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace Cslib.Crypto.LFSR

/-- One clock transition of an `n`-bit register, with coordinate `0` the output end.
Addition of `Bool`s is XOR; the empty tap sum is `false`. Each cell except the last copies its
next higher neighbour; the last cell receives the XOR of the old tapped bits. -/
def step (n : ℕ) (taps : Finset (Fin n)) (state : Fin n → Bool) : Fin n → Bool :=
  fun j => if h : j.val + 1 < n then state ⟨j.val + 1, h⟩ else ∑ v ∈ taps, state v

/-- The bit output before the shift at clock `i`, starting from `seed` at clock `0`. -/
def output (n : ℕ) (hn : 0 < n) (taps : Finset (Fin n))
    (seed : Fin n → Bool) (i : ℕ) : Bool :=
  ((step n taps)^[i] seed) ⟨0, hn⟩

/-- The generator maps a seed to its first `ℓ` output bits. -/
def generator (n : ℕ) (hn : 0 < n) (taps : Finset (Fin n)) (ℓ : ℕ)
    (seed : Fin n → Bool) : Fin ℓ → Bool :=
  fun i => output n hn taps seed i.val

/-- **Linear feedback shift register recurrence.** For an `n`-bit state
`(bₙ₋₁, …, b₀)` with taps in `{0, …, n - 1}`, each clock outputs the current `b₀`
computes `b = ∑ v ∈ taps, bᵥ` by XOR, and shifts to `(b, bₙ₋₁, …, b₁)`.
Its output stream satisfies `yᵢ₊ₙ = ∑ v ∈ taps, yᵢ₊ᵥ`.
The generator is the length-`ℓ` prefix of this stream, so the recurrence applies
within that prefix whenever `i + n < ℓ`. The hypothesis `0 < n` makes `b₀`
available; no restriction is imposed on the taps or seed.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023; J. L. Massey, “Shift-Register Synthesis and BCH Decoding”,
IEEE Transactions on Information Theory 15(1), 1969. -/
theorem_wanted output_recurrence (n : ℕ) (hn : 0 < n) (taps : Finset (Fin n))
    (seed : Fin n → Bool) (i : ℕ) :
    output n hn taps seed (i + n) = ∑ v ∈ taps, output n hn taps seed (i + v.val)

end Cslib.Crypto.LFSR

end
