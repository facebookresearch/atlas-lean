/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Discrete-time renewal equations for population birth rates

The births `b(t)` of a population at the times `t ∈ ℕ` satisfy the renewal equation
`b(t) = ∑_{s=1}^t k(s) b(t - s) + g(t)`, where `k(s)` is the expected number of offspring produced
at age `s ≥ 1` by an individual born at time `0` and `g(t)` collects the births from the
individuals present at time `0` (`RenewalEq`). For a vector of births `B(t) ∈ ℝ^m` by birth state
the kernel `K(s)` is an `m × m` matrix (`SystemRenewalEq`). The `z`-transforms are
`k̄(z) = ∑_{s ≥ 1} k(s) z^{-s}` (`kbar`), `ḡ(z) = ∑_{t ≥ 0} g(t) z^{-t}` (`gbar`) and their matrix
versions (`Kbar`, `Gbar`).

## Main definitions

* `IsRenewalKernel`: the assumptions A1–A3 on a scalar kernel `k`.
* `kbar`, `gbar`, `R₀`, `meanAge`, `meanAgeAt`: the transforms, the basic reproduction number
  `∑_{s ≥ 1} k(s)`, the mean age `∑_{s ≥ 1} s k(s)` and its weighted version.
* `RenewalEq`: the scalar renewal equation.
* `IsSystemKernel`: the assumptions A4–A7 on a matrix kernel `K` with resolvent `R`.
* `Kbar`, `Gbar`, `radiusKbar`, `SystemRenewalEq`: the transforms, the spectral radius of
  `K̄(z)` and the renewal equation for systems.

## References

* B. Boldin, O. Diekmann and J. A. J. Metz, *Population growth in discrete time: a renewal
  equation oriented survey*, Journal of Difference Equations and Applications 30 (2024),
  1062–1090, <https://doi.org/10.1080/10236198.2023.2265499>; author version arXiv:2306.09193,
  whose numbering is used: Section 2.1 (assumptions A1–A3, equations (2.2), (2.4), (2.7)–(2.8)) and
  Section 2.2 (assumptions A4–A7, equations (2.11)–(2.13), (2.16)–(2.18)).
-/

@[expose] public section

namespace Domains.Biology.Ecology.DiscreteRenewal

open Finset
open scoped Matrix

/-- The **basic reproduction number** `ℛ₀ = ∑_{s ≥ 1} k(s)`: the expected lifetime offspring (the
sum over the ages `s ≥ 1`; the value `k 0` is not used).

Source: Boldin–Diekmann–Metz (2024), Section 2.1, assumption A2. -/
noncomputable def R₀ (k : ℕ → ℝ) : ℝ :=
  ∑' s : ℕ, k (s + 1)

/-- The **mean age** `∑_{s ≥ 1} s k(s)` at childbearing (`0` if the series diverges).

Source: Boldin–Diekmann–Metz (2024), Section 2.1, Theorem 2.1. -/
noncomputable def meanAge (k : ℕ → ℝ) : ℝ :=
  ∑' s : ℕ, ((s : ℝ) + 1) * k (s + 1)

/-- The **mean age** `∑_{s ≥ 1} s k(s) z^{-s}` at childbearing weighted by `z^{-s}` (`0` if the
series diverges), the denominator of the limit for `ℛ₀ > 1`.

Source: Boldin–Diekmann–Metz (2024), Section 2.1, Theorem 2.1. -/
noncomputable def meanAgeAt (k : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' s : ℕ, ((s : ℝ) + 1) * k (s + 1) * (z⁻¹) ^ (s + 1)

/-- The **`z`-transform** `k̄(z) = ∑_{s ≥ 1} k(s) z^{-s}` of the kernel `k` (`0` if the series
diverges).

Source: Boldin–Diekmann–Metz (2024), Section 2.1, equation (2.4). -/
noncomputable def kbar (k : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' s : ℕ, k (s + 1) * (z⁻¹) ^ (s + 1)

/-- The **`z`-transform** `ḡ(z) = ∑_{t ≥ 0} g(t) z^{-t}` of the input `g` (`0` if the series
diverges).

Source: Boldin–Diekmann–Metz (2024), Section 2.1. -/
noncomputable def gbar (g : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' t : ℕ, g t * (z⁻¹) ^ t

/-- The **assumptions A1–A3** on the scalar kernel `k`: `k(t) ≥ 0` for all `t` and `k(t) > 0` for
some `t ≥ 1` (A1); `ℛ₀ = ∑_{s ≥ 1} k(s)` is finite (A2); and `k` is not periodic, that is, the
greatest common divisor of the ages `s ≥ 1` with `k(s) > 0` is `1` (A3).

Source: Boldin–Diekmann–Metz (2024), Section 2.1, assumptions A1–A3. -/
structure IsRenewalKernel (k : ℕ → ℝ) : Prop where
  /-- A1: `k ≥ 0`. -/
  nonneg : ∀ t, 0 ≤ k t
  /-- A1: `k(t) > 0` for some `t ≥ 1`. -/
  exists_pos : ∃ t, 1 ≤ t ∧ 0 < k t
  /-- A2: `ℛ₀ < ∞`. -/
  summable : Summable fun s : ℕ => k (s + 1)
  /-- A3: the gcd of the ages with `k(s) > 0` is `1`. -/
  not_periodic : ∀ d : ℕ, (∀ s, 1 ≤ s → 0 < k s → d ∣ s) → d = 1

/-- The **renewal equation** `b(t) = ∑_{s=1}^t k(s) b(t - s) + g(t)` for all `t ∈ ℕ` (for `t = 0`
it is `b(0) = g(0)`).

Source: Boldin–Diekmann–Metz (2024), Section 2.1, equation (2.2). -/
def RenewalEq (k g b : ℕ → ℝ) : Prop :=
  ∀ t, b t = ∑ s ∈ Icc 1 t, k s * b (t - s) + g t

variable {m : ℕ}

/-- The **`z`-transform** `K̄(z) = ∑_{s ≥ 1} K(s) z^{-s}` of the matrix kernel `K`, entrywise (`0`
in the entries where the series diverges).

Source: Boldin–Diekmann–Metz (2024), Section 2.2, equation (2.11). -/
noncomputable def Kbar (K : ℕ → Matrix (Fin m) (Fin m) ℝ) (z : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ∑' s : ℕ, K (s + 1) i j * (z⁻¹) ^ (s + 1)

/-- The **`z`-transform** `Ḡ(z) = ∑_{t ≥ 0} G(t) z^{-t}` of the input vector `G`, entrywise.

Source: Boldin–Diekmann–Metz (2024), Section 2.2. -/
noncomputable def Gbar (G : ℕ → Fin m → ℝ) (z : ℝ) : Fin m → ℝ :=
  fun i => ∑' t : ℕ, G t i * (z⁻¹) ^ t

/-- The matrix `∑_{s ≥ 1} s z^{-s} K(s)` of the mean ages, entrywise.

Source: Boldin–Diekmann–Metz (2024), Section 2.2, Theorem 2.5. -/
noncomputable def meanAgeMatrix (K : ℕ → Matrix (Fin m) (Fin m) ℝ) (z : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ∑' s : ℕ, ((s : ℝ) + 1) * (z⁻¹) ^ (s + 1) * K (s + 1) i j

/-- The **spectral radius** of `K̄(z)`, a real number: the largest modulus of its complex
eigenvalues. `ℛ₀ = radiusKbar K 1` and the Euler–Lotka condition is `radiusKbar K ρ = 1`.

Source: Boldin–Diekmann–Metz (2024), Section 2.2, equations (2.12)–(2.13). -/
noncomputable def radiusKbar (K : ℕ → Matrix (Fin m) (Fin m) ℝ) (z : ℝ) : ℝ :=
  (spectralRadius ℂ ((Kbar K z).map ((↑) : ℝ → ℂ))).toReal

/-- The **renewal equation for systems** `B(t) = ∑_{s=1}^t K(s) B(t - s) + G(t)` for all
`t ∈ ℕ`, with the vector of births `B(t) ∈ ℝ^m` by birth state.

Source: Boldin–Diekmann–Metz (2024), Section 2.2. -/
def SystemRenewalEq (K : ℕ → Matrix (Fin m) (Fin m) ℝ) (G B : ℕ → Fin m → ℝ) : Prop :=
  ∀ t, B t = ∑ s ∈ Icc 1 t, K s *ᵥ B (t - s) + G t

/-- The **assumptions A4–A7** on the matrix kernel `K`, with `R` the resolvent
`R = K * R + K`, `R(t) = ∑_{s=1}^{t-1} K(s) R(t - s) + K(t)`: `K(0) = 0`, `K(t) ≥ 0` entrywise and
`K(t) ≠ 0` for some `t` (A4); `∑_t ‖K(t)‖ < ∞`, which for nonnegative entries is the summability of
every entry (A5); `R(t₀) ≫ 0` for some `t₀` (A6); and `R(t₁) ≠ 0`, `R(t₂) ≠ 0` for some `t₁`, `t₂`
with `gcd (t₁, t₂) = 1` (A7).

Source: Boldin–Diekmann–Metz (2024), Section 2.2, assumptions A4–A7 and equation (2.16). -/
structure IsSystemKernel (K R : ℕ → Matrix (Fin m) (Fin m) ℝ) : Prop where
  /-- `K(0) = 0`. -/
  zero : K 0 = 0
  /-- A4: `K ≥ 0` entrywise. -/
  nonneg : ∀ t i j, 0 ≤ K t i j
  /-- A4: `K(t) ≠ 0` for some `t`. -/
  exists_ne_zero : ∃ t, K t ≠ 0
  /-- A5: every entry of `K` is summable. -/
  summable : ∀ i j, Summable fun t => K t i j
  /-- The resolvent equation `R(t) = ∑_{s=1}^{t-1} K(s) R(t - s) + K(t)`. -/
  resolvent : ∀ t, R t = ∑ s ∈ Ico 1 t, K s * R (t - s) + K t
  /-- A6: `R(t₀) ≫ 0` for some `t₀`. -/
  exists_pos : ∃ t₀, ∀ i j, 0 < R t₀ i j
  /-- A7: `R(t₁) ≠ 0` and `R(t₂) ≠ 0` for some coprime `t₁`, `t₂`. -/
  coprime : ∃ t₁ t₂, R t₁ ≠ 0 ∧ R t₂ ≠ 0 ∧ Nat.gcd t₁ t₂ = 1

end Domains.Biology.Ecology.DiscreteRenewal
