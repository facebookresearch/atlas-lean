/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Streaming.Algorithm
public import MathlibExt.Probability.Streaming.AMSSketch
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Function.Basic
public import MathlibExt.ComputerScience.TurnstileStream

/-!
# Turnstile streams, support size and linear sketches

A turnstile stream over `[n]` is a sequence of updates `(iₜ, Δₜ) ∈ [n] × ℤ` acting on a
vector `x ∈ ℤⁿ`, initially zero, by `x_{iₜ} ← x_{iₜ} + Δₜ`, with the promise that every
coordinate of `x` stays in `{-M, …, M}` throughout the stream; the number of updates is not
bounded. The bound `M = poly(n)` is a promise on the family of streams as `n` varies, not on
one stream at one fixed `n`. The stream is insertion-only if every `Δₜ = +1` (then `x`
is the frequency vector of the stream of elements `i₁, i₂, …`), and strict turnstile if
`x ≥ 0` coordinatewise at the end of the stream. With `‖x‖₀ = |{i : xᵢ ≠ 0}|` and
`‖x‖ₚᵖ = ∑ᵢ |xᵢ|ᵖ` for real `p > 0`, the insertion-only case gives `‖x‖₀ = F₀`, the number
of distinct elements, and `‖x‖ₚᵖ = Fₚ`, the `p`-th frequency moment. A linear sketch is a
streaming algorithm whose memory, apart from its random seed, is `Ax` for a random matrix `A`
with few rows. Some results strengthen the promise (for instance `x ≥ 0` or `x ∈ {0, 1}ⁿ`
after every update); those refinements belong to the results that assume them.

Sources: H. Jowhari, M. Sağlam and G. Tardos, "Tight Bounds for Lp Samplers, Finding
Duplicates in Streams, and Related Problems", PODS 2011, arXiv:1012.4889, Section 1
(notation); D. M. Kane, J. Nelson and D. P. Woodruff, "An Optimal Algorithm for the
Distinct Elements Problem", PODS 2010.

## Main definitions

- `IsTurnstileStream`: the boundedness promise for an explicit bound `M`.
- `IsPolyBounded`: the `M = poly(n)` promise on a family of bounds indexed by `n`.
- `IsStrictTurnstile`: the strict turnstile promise.
- `LinearSketch`: a streaming algorithm whose memory is `Ax`, with `Ax` recoverable from
  the memory and the seed on bounded streams, over any commutative ring (plain `ℤ`, or
  `ZMod p` for the variant reduced modulo a prime).

`frequencyVector`, `IsInsertionOnly`, `supportSize` and `momentPow` are defined in
`MathlibExt.ComputerScience.TurnstileStream`, and `insertionOnly_correspondence` is proved
there.
-/

@[expose] public section

open scoped Matrix

namespace MathlibExt.Probability.Streaming

/-- **Turnstile stream under an explicit bound.** The promise that every coordinate of the
frequency vector stays in `{-M, …, M}` after every prefix of the updates `u` (in particular
at the end), for the bound `M` given as a parameter (H. Jowhari, M. Sağlam and G. Tardos,
PODS 2011, arXiv:1012.4889, Section 1). The number of updates is not bounded. The
`M = poly(n)` promise is asymptotic on the family of streams as `n` varies; see
`IsPolyBounded`. -/
def IsTurnstileStream {n : ℕ} (M : ℕ) (u : List (Fin n × ℤ)) : Prop :=
  ∀ k ≤ u.length, ∀ i, |frequencyVector (u.take k) i| ≤ (M : ℤ)

/-- **Polynomially bounded family.** A bound function `M : ℕ → ℕ` has polynomial growth when
two constants bound every value: `M n ≤ c * n ^ d + c` for all `n`, with `c` and `d` fixed
before `n` varies. This is the `M = poly(n)` promise of the turnstile model (H. Jowhari,
M. Sağlam and G. Tardos, PODS 2011, arXiv:1012.4889, Section 1), which constrains a family
of streams indexed by `n`, not one stream at one fixed `n`. -/
def IsPolyBounded (M : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ n, M n ≤ c * n ^ d + c

/-- **Strict turnstile stream.** The frequency vector is coordinatewise nonnegative at the
end of the stream (H. Jowhari, M. Sağlam and G. Tardos, PODS 2011, arXiv:1012.4889,
Section 1). Negative updates, and negative intermediate coordinates, are still allowed:
for instance the updates `(i, -1), (i, +1)` form a strict turnstile stream. -/
def IsStrictTurnstile {n : ℕ} (u : List (Fin n × ℤ)) : Prop :=
  ∀ i, 0 ≤ frequencyVector u i

/-- **Linear sketch.** Let `S` be a commutative ring. Each seed `r` specifies a `k × n` matrix `Aᵣ`
over `S`, with no restriction on `k`. For every signed-update stream whose integer frequency
coordinates stay between `−M` and `M` at every prefix, let `x` be its final frequency vector, viewed
in `S`. The final `s`-bit state is `encode(Aᵣ x)`, and decoding that state with `r` returns `Aᵣ x`.
The seed is supplied separately from those `s` bits. Jowhari, Sağlam and Tardos (PODS 2011,
arXiv:1012.4889, §1, Notation) describe real linear maps, use polynomially bounded integer entries
for space accounting, and count stored randomness in the standard space bound. -/
structure LinearSketch (n : ℕ) (R S : Type*) [CommRing S] (s k M : ℕ) where
  /-- The random sketching matrix: one `k × n` matrix per seed. -/
  matrix : R → Matrix (Fin k) (Fin n) S
  /-- The underlying streaming algorithm over turnstile updates. -/
  algo : StreamingAlgorithm (Fin n × ℤ) R s
  /-- The memory content is an encoding of the sketched vector. -/
  encode : (Fin k → S) → Fin (2 ^ s)
  /-- The sketched vector recovered from the memory content and the seed. -/
  decode : R → Fin (2 ^ s) → (Fin k → S)
  /-- The memory after reading an `M`-bounded stream `u` is the encoding of `Ax`. -/
  memory_eq : ∀ (r : R) (u : List (Fin n × ℤ)), IsTurnstileStream M u →
    u.foldl (algo.step r) (algo.init r) =
      encode (matrix r *ᵥ fun i => (frequencyVector u i : S))
  /-- The memory and the seed determine `Ax` on `M`-bounded streams. -/
  decode_eq : ∀ (r : R) (u : List (Fin n × ℤ)), IsTurnstileStream M u →
    decode r (u.foldl (algo.step r) (algo.init r)) =
      matrix r *ᵥ fun i => (frequencyVector u i : S)

end MathlibExt.Probability.Streaming
