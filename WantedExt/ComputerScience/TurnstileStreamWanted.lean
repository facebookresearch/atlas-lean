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

- `frequencyVector`: the vector `x` obtained by applying a list of turnstile updates.
- `IsTurnstileStream`: the boundedness promise for an explicit bound `M`.
- `IsPolyBounded`: the `M = poly(n)` promise on a family of bounds indexed by `n`.
- `IsInsertionOnly`, `IsStrictTurnstile`: the insertion-only and strict turnstile promises.
- `supportSize`, `momentPow`: `‖x‖₀` and `‖x‖ₚᵖ` of a frequency vector, the latter for
  real `p`.
- `LinearSketch`: a streaming algorithm whose memory is `Ax`, with `Ax` recoverable from
  the memory and the seed on bounded streams, over any commutative ring (plain `ℤ`, or
  `ZMod p` for the variant reduced modulo a prime).

## Main result

- `insertionOnly_correspondence`: in the insertion-only case the frequency vector agrees
  with `AMS.freq`, its support size is the number of distinct elements, and its real-`p`
  moment is the corresponding frequency moment (proof deferred).
-/

@[expose] public section

open scoped Matrix

namespace MathlibExt.Probability.Streaming

/-- **Frequency vector of a turnstile stream.** The vector `x ∈ ℤⁿ`, initially zero, obtained
from the updates `u = ((iₜ, Δₜ))ₜ` by `x_{iₜ} ← x_{iₜ} + Δₜ` (H. Jowhari, M. Sağlam and
G. Tardos, PODS 2011, arXiv:1012.4889, Section 1). -/
def frequencyVector {n : ℕ} (u : List (Fin n × ℤ)) : Fin n → ℤ :=
  u.foldl (fun (x : Fin n → ℤ) (p : Fin n × ℤ) =>
    Function.update x p.1 (x p.1 + p.2)) 0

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

/-- **Insertion-only stream.** Every update is `Δₜ = +1` (H. Jowhari, M. Sağlam and
G. Tardos, PODS 2011, arXiv:1012.4889, Section 1). -/
def IsInsertionOnly {n : ℕ} (u : List (Fin n × ℤ)) : Prop :=
  ∀ p ∈ u, p.2 = 1

/-- **Strict turnstile stream.** The frequency vector is coordinatewise nonnegative at the
end of the stream (H. Jowhari, M. Sağlam and G. Tardos, PODS 2011, arXiv:1012.4889,
Section 1). Negative updates, and negative intermediate coordinates, are still allowed:
for instance the updates `(i, -1), (i, +1)` form a strict turnstile stream. -/
def IsStrictTurnstile {n : ℕ} (u : List (Fin n × ℤ)) : Prop :=
  ∀ i, 0 ≤ frequencyVector u i

/-- **Support size.** `‖x‖₀ = |{i : xᵢ ≠ 0}|` (H. Jowhari, M. Sağlam and
G. Tardos, PODS 2011, arXiv:1012.4889, Section 1). -/
def supportSize {n : ℕ} (x : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

/-- **Moment.** For an integer vector `x` of length `n` and a real exponent `p`, sum `|xᵢ|ᵖ` over
all coordinates, taking `a⁰ = 1` even for `a = 0`, and `0ᵖ = 0` for `p ≠ 0`. At `p = 0` this counts
every coordinate, not just the nonzero ones. Jowhari, Sağlam and Tardos (PODS 2011, arXiv:1012.4889,
§1, Definition 1) use the norm-power `‖x‖ₚᵖ` for `p > 0`; their sampler at zero samples uniformly
from the nonzero coordinates. -/
noncomputable def momentPow {n : ℕ} (x : Fin n → ℤ) (p : ℝ) : ℝ :=
  ∑ i, |(x i : ℝ)| ^ p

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

/-- **Insertion-only correspondence.** Let `u` be an insertion-only turnstile stream over
`[n]` and `p > 0` real. Then the frequency vector `x` of `u` is the frequency vector of the
stream of elements: each coordinate agrees with `AMS.freq`; its support size `‖x‖₀` is
`F₀`, the number of distinct elements; and `‖x‖ₚᵖ` is `Fₚ`, the real-exponent frequency
moment `∑ i, (freq i) ^ p` (H. Jowhari, M. Sağlam and G. Tardos, PODS 2011,
arXiv:1012.4889, Section 1, notation; the distinct-elements case is D. M. Kane, J. Nelson
and D. P. Woodruff, PODS 2010). -/
public theorem_wanted insertionOnly_correspondence {n : ℕ} {p : ℝ} (hp : 0 < p)
    (u : List (Fin n × ℤ)) (hins : IsInsertionOnly u) :
    (∀ i : Fin n, (frequencyVector u i : ℝ) = AMS.freq (u.map Prod.fst) i) ∧
      supportSize (frequencyVector u) = (u.map Prod.fst).toFinset.card ∧
      momentPow (frequencyVector u) p = ∑ i, (AMS.freq (u.map Prod.fst) i) ^ p

end MathlibExt.Probability.Streaming
