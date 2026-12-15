/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Linear feedback shift registers

`Cslib.Crypto.LFSR.step` shifts an `n`-bit register and inserts the XOR of its tapped bits.
`Cslib.Crypto.LFSR.output` gives the bit at coordinate `0` before each clock transition.

## Main results

* `Cslib.Crypto.LFSR.output_recurrence`: for `0 < n`, arbitrary taps and an arbitrary seed,
  the output after `n` further clocks is the XOR of the outputs at the tapped offsets.

The private lemmas `Cslib.Crypto.LFSR.iterate_shift`, `Cslib.Crypto.LFSR.output_add` and
`Cslib.Crypto.LFSR.output_length` track a bit as it shifts to coordinate `0`, identify tapped
coordinates with later outputs, and identify the feedback bit.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023; J. L. Massey, “Shift-Register Synthesis and BCH Decoding”,
IEEE Transactions on Information Theory 15(1), 1969.
-/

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

private theorem iterate_shift (n : ℕ) (taps : Finset (Fin n)) (seed : Fin n → Bool)
    (k : ℕ) (j : Fin n) (h : j.val + k < n) :
    ((step n taps)^[k] seed) j = seed ⟨j.val + k, h⟩ := by
  induction k generalizing seed with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (step n taps seed) (by omega)]
    simp only [step, dite_eq_left (by omega : j.val + k + 1 < n)]
    congr 1

private theorem output_add (n : ℕ) (hn : 0 < n) (taps : Finset (Fin n))
    (seed : Fin n → Bool) (i k : ℕ) (hk : k < n) :
    output n hn taps seed (i + k) = ((step n taps)^[i] seed) ⟨k, hk⟩ := by
  rw [output, Nat.add_comm i k, Function.iterate_add_apply]
  simpa using iterate_shift n taps ((step n taps)^[i] seed) k ⟨0, hn⟩ (by simpa using hk)

private theorem output_length (n : ℕ) (hn : 0 < n) (taps : Finset (Fin n))
    (seed : Fin n → Bool) : output n hn taps seed n = ∑ v ∈ taps, seed v := by
  rw [output]
  have hclock : n = (n - 1) + 1 := by omega
  rw [congrArg (fun k => ((step n taps)^[k] seed) ⟨0, hn⟩) hclock,
    Function.iterate_succ_apply]
  rw [iterate_shift n taps (step n taps seed) (n - 1) ⟨0, hn⟩
    (by change 0 + (n - 1) < n; omega)]
  have hlast : ¬(n - 1 + 1 < n) := by omega
  simp [step, hlast]

/-- **Linear feedback shift register recurrence.** For an $n$-bit state
$(b_{n-1}, \dots, b_0)$ with taps in $\{0, \dots, n-1\}$, each clock outputs the current $b_0$,
computes $b = \sum_{v \in \mathrm{taps}} b_v$ by XOR, and shifts to $(b, b_{n-1}, \dots, b_1)$.
Its output stream $(y_i)$ satisfies $y_{i+n} = \sum_{v \in \mathrm{taps}} y_{i+v}$.
The hypothesis $0 < n$ makes $b_0$ available; no restriction is imposed on the taps or seed.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6, 2023; J. L. Massey, “Shift-Register Synthesis and BCH Decoding”,
IEEE Transactions on Information Theory 15(1), 1969. -/
public theorem output_recurrence (n : ℕ) (hn : 0 < n) (taps : Finset (Fin n))
    (seed : Fin n → Bool) (i : ℕ) :
    output n hn taps seed (i + n) = ∑ v ∈ taps, output n hn taps seed (i + v.val)
    := by
  calc
    output n hn taps seed (i + n) = output n hn taps ((step n taps)^[i] seed) n := by
      simp only [output, Nat.add_comm i n, Function.iterate_add_apply]
    _ = ∑ v ∈ taps, ((step n taps)^[i] seed) v := output_length n hn taps _
    _ = ∑ v ∈ taps, output n hn taps seed (i + v.val) := by
      apply Finset.sum_congr rfl
      intro v _
      exact (output_add n hn taps seed i v.val v.isLt).symm

end Cslib.Crypto.LFSR

end
