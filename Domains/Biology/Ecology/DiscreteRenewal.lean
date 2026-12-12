/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Renewal.ScoreLadder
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

* `IsRenewalKernel`: the assumptions A1–A3 on a scalar kernel `k` (with `k 0 = 0`).
* `kbar`, `gbar`, `R₀`, `meanAge`, `meanAgeAt`: the transforms, the basic reproduction number
  `∑_{s ≥ 1} k(s)`, the mean age `∑_{s ≥ 1} s k(s)` and its weighted version.
* `RenewalEq`: the scalar renewal equation (`renewalEq_iff_isRenewalSolution`: it is
  `MathlibExt.Probability.Renewal.IsRenewalSolution`).
* `IsSystemKernel`: the assumptions A4–A7 on a matrix kernel `K` with resolvent `R`.
* `Kbar`, `Gbar`, `radiusKbar`, `IsEulerLotkaRoot`, `SystemRenewalEq`: the transforms, the spectral
  radius of `K̄(z)`, the roots of the Euler–Lotka equation and the renewal equation for systems.

## Main results

* `tendsto_of_critical`: Feller's theorem for `ℛ₀ = 1` and a finite mean age, from the discrete key
  renewal theorem `MathlibExt.Probability.Renewal.tendsto_of_isRenewalSolution`.
* `tendsto_of_supercritical`: Feller's theorem for `ℛ₀ > 1` at a root `ρ` of the Euler–Lotka
  equation with a finite tilted mean age, from the exponentially tilted key renewal theorem
  `MathlibExt.Probability.Renewal.tendsto_exp_mul_of_isRenewalSolution` with `θ = -log ρ`.

## References

* B. Boldin, O. Diekmann and J. A. J. Metz, *Population growth in discrete time: a renewal
  equation oriented survey*, Journal of Difference Equations and Applications 30 (2024),
  1062–1090, <https://doi.org/10.1080/10236198.2023.2265499>; author version arXiv:2306.09193v2,
  whose numbering is used: Section 2.1 (assumptions A1–A3, equations (2.2), (2.4), (2.7)–(2.8)) and
  Section 2.2 (assumptions A4–A7, equations (2.11)–(2.13), (2.16)–(2.18)).
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
  Chapter XIII (the renewal theorem, used through `MathlibExt.Probability.Renewal`).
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

/-- The **assumptions A1–A3** on the scalar kernel `k`: `k(0) = 0` (ages start at `1`), `k(t) ≥ 0`
for all `t` and `k(t) > 0` for some `t ≥ 1` (A1); `ℛ₀ = ∑_{s ≥ 1} k(s)` is finite (A2); and `k` is
not periodic, that is, the greatest common divisor (`Nat.setGcd`) of the ages `s` with `k(s) > 0`
is `1` (A3).

Source: Boldin–Diekmann–Metz (2024), Section 2.1, assumptions A1–A3. -/
structure IsRenewalKernel (k : ℕ → ℝ) : Prop where
  /-- The ages start at `1`. -/
  zero : k 0 = 0
  /-- A1: `k ≥ 0`. -/
  nonneg : ∀ t, 0 ≤ k t
  /-- A1: `k(t) > 0` for some `t ≥ 1`. -/
  exists_pos : ∃ t, 1 ≤ t ∧ 0 < k t
  /-- A2: `ℛ₀ < ∞`. -/
  summable : Summable fun s : ℕ => k (s + 1)
  /-- A3: the gcd of the ages with `k(s) > 0` is `1`. -/
  not_periodic : Nat.setGcd {s | 0 < k s} = 1

/-- The **renewal equation** `b(t) = ∑_{s=1}^t k(s) b(t - s) + g(t)` for all `t ∈ ℕ` (for `t = 0`
it is `b(0) = g(0)`).

Source: Boldin–Diekmann–Metz (2024), Section 2.1, equation (2.2). -/
def RenewalEq (k g b : ℕ → ℝ) : Prop :=
  ∀ t, b t = ∑ s ∈ Icc 1 t, k s * b (t - s) + g t

-- For a kernel with `k 0 = 0` the renewal equation is the one of `MathlibExt.Probability.Renewal`.
theorem renewalEq_iff_isRenewalSolution {k g b : ℕ → ℝ} (hk0 : k 0 = 0) :
    RenewalEq k g b ↔ MathlibExt.Probability.Renewal.IsRenewalSolution k g b := by
  unfold RenewalEq MathlibExt.Probability.Renewal.IsRenewalSolution
  refine forall_congr' fun t => ?_
  rw [show Finset.range (t + 1) = insert 0 (Icc 1 t) by ext x; simp [Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), hk0, zero_mul, zero_add, add_comm]

/-- **Feller's renewal theorem for `ℛ₀ = 1` with a finite mean age.** If `k` satisfies A1–A3,
`g ≥ 0` is summable, `b` solves the renewal equation, `ℛ₀ = 1` and `∑_{s ≥ 1} s k(s) = μ`, then
`b(t) → ḡ(1) / μ`. This is the discrete key renewal theorem of
`MathlibExt.Probability.Renewal.tendsto_of_isRenewalSolution`.

Source: Boldin–Diekmann–Metz (2024), Theorem 2.1 (the case of a finite mean age). -/
theorem tendsto_of_critical {k g b : ℕ → ℝ} (hk : IsRenewalKernel k) (hg : Summable g)
    (hb : RenewalEq k g b) (hR : R₀ k = 1) {μ : ℝ}
    (hμ : HasSum (fun s : ℕ => (s : ℝ) * k s) μ) :
    Filter.Tendsto b Filter.atTop (nhds (gbar g 1 / μ)) := by
  have hsum : HasSum k 1 := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    have h1 := hk.summable.hasSum
    rw [show (∑' s : ℕ, k (s + 1)) = 1 from hR] at h1
    simpa [hk.zero] using h1
  have h := MathlibExt.Probability.Renewal.tendsto_of_isRenewalSolution hk.zero hk.nonneg hsum
    hk.not_periodic hμ hg ((renewalEq_iff_isRenewalSolution hk.zero).mp hb)
  simpa [gbar] using h

/-- **Feller's renewal theorem for `ℛ₀ > 1` with a finite tilted mean age.** If `k` satisfies
A1–A3, `ρ > 0` solves the Euler–Lotka equation `∑_{s ≥ 1} k(s) ρ^{-s} = 1`, the tilted mean age
`∑_{s ≥ 1} s k(s) ρ^{-s}` is `μ`, `∑_t g(t) ρ^{-t}` converges and `b` solves the renewal equation,
then `ρ^{-t} b(t) → ḡ(ρ) / μ`. This is the exponentially tilted key renewal theorem of
`MathlibExt.Probability.Renewal.tendsto_exp_mul_of_isRenewalSolution` with `θ = -log ρ`.

Source: Boldin–Diekmann–Metz (2024), Theorem 2.1 (the case of a finite tilted mean age). -/
theorem tendsto_of_supercritical {k g b : ℕ → ℝ} (hk : IsRenewalKernel k) {ρ : ℝ} (hρ : 0 < ρ)
    (hEL : HasSum (fun s : ℕ => k s * (ρ⁻¹) ^ s) 1) {μ : ℝ}
    (hμ : HasSum (fun s : ℕ => (s : ℝ) * (k s * (ρ⁻¹) ^ s)) μ)
    (hg : Summable fun t : ℕ => g t * (ρ⁻¹) ^ t) (hb : RenewalEq k g b) :
    Filter.Tendsto (fun t : ℕ => (ρ⁻¹) ^ t * b t) Filter.atTop (nhds (gbar g ρ / μ)) := by
  have he : ∀ s : ℕ, Real.exp (-Real.log ρ * s) = (ρ⁻¹) ^ s := fun s => by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hρ]
  have h := MathlibExt.Probability.Renewal.tendsto_exp_mul_of_isRenewalSolution (θ := -Real.log ρ)
    hk.zero hk.nonneg (by simpa only [he] using hEL) hk.not_periodic (by simpa only [he] using hμ)
    (by simp only [he]; simpa only [mul_comm] using hg)
    ((renewalEq_iff_isRenewalSolution hk.zero).mp hb)
  simp only [he] at h
  simpa only [gbar, mul_comm] using h

variable {m : ℕ}

/-- The **`z`-transform** `K̄(z) = ∑_{s ≥ 1} K(s) z^{-s}` of the matrix kernel `K`, entrywise (`0`
in the entries where the series diverges, so `K̄(z)` is meaningful only when every entry
converges: `Summable fun s => K (s + 1) i j * (z⁻¹) ^ (s + 1)`).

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
eigenvalues. `ℛ₀ = radiusKbar K 1` and the Euler–Lotka condition is `radiusKbar K ρ = 1` together
with the convergence of the series of `K̄(ρ)` (the value `0` of a diverging series would otherwise
count as an entry).

Source: Boldin–Diekmann–Metz (2024), Section 2.2, equations (2.12)–(2.13). -/
noncomputable def radiusKbar (K : ℕ → Matrix (Fin m) (Fin m) ℝ) (z : ℝ) : ℝ :=
  (spectralRadius ℂ ((Kbar K z).map ((↑) : ℝ → ℂ))).toReal

/-- `ρ` is a **root of the Euler–Lotka equation** of the matrix kernel `K`: `ρ > 0`, every entry of
the series `K̄(ρ) = ∑_{s ≥ 1} K(s) ρ^{-s}` converges, and the spectral radius of `K̄(ρ)` is `1`.

Source: Boldin–Diekmann–Metz (2024), Section 2.2, equation (2.13). -/
def IsEulerLotkaRoot (K : ℕ → Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ (∀ i j, Summable fun s : ℕ => K (s + 1) i j * (ρ⁻¹) ^ (s + 1)) ∧ radiusKbar K ρ = 1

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
