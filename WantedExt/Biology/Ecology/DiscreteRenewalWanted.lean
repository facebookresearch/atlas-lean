/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.DiscreteRenewal

/-!
# Discrete renewal theorems of Feller and Thieme for population birth rates

Statements about the discrete-time renewal equation of
`Domains.Biology.Ecology.DiscreteRenewal`:

* `feller_subcritical`, `feller_critical`, `feller_supercritical`: Feller's renewal theorem for the
  scalar equation `b(t) = ∑_{s=1}^t k(s) b(t - s) + g(t)` with `ℛ₀ < 1`, `ℛ₀ = 1` and `ℛ₀ > 1`;
* `thieme_supercritical`: Thieme's renewal theorem for systems with `ℛ₀ > 1`: the births grow like
  `ρ^t` with the stable birth-state distribution `Φ`.

The case `ℛ₀ = 1` of Thieme's theorem is not stated: the source's Theorem 2.5 as printed does not
cover it for a bounded input.

## References

* B. Boldin, O. Diekmann and J. A. J. Metz, *Population growth in discrete time: a renewal
  equation oriented survey*, Journal of Difference Equations and Applications 30 (2024),
  1062–1090, <https://doi.org/10.1080/10236198.2023.2265499>; author version arXiv:2306.09193v2,
  whose numbering is used: Section 2.1, Theorem 2.1 (Feller's renewal theorem) and Section 2.2,
  Theorem 2.5 (Thieme's renewal theorem).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.DiscreteRenewalWanted

open Filter Topology
open scoped Matrix
open Domains.Biology.Ecology.DiscreteRenewal

/-- **Feller's renewal theorem, `ℛ₀ < 1`.** If `k` satisfies A1–A3, `g ≥ 0` is summable and `b`
solves the renewal equation with `ℛ₀ = ∑_{s ≥ 1} k(s) < 1`, then `b(t) → 0` and
`∑_{t ≥ 0} b(t) = ḡ(1) / (1 - ℛ₀)`.

Source: Boldin–Diekmann–Metz (2024), Theorem 2.1. -/
theorem_wanted feller_subcritical {k g b : ℕ → ℝ} (hk : IsRenewalKernel k)
    (hg₀ : ∀ t, 0 ≤ g t) (hg : Summable g) (hb : RenewalEq k g b) (hR : R₀ k < 1) :
    Tendsto b atTop (𝓝 0) ∧ HasSum b (gbar g 1 / (1 - R₀ k))

/-- **Feller's renewal theorem, `ℛ₀ = 1`.** If `k` satisfies A1–A3, `g ≥ 0` is summable and `b`
solves the renewal equation with `ℛ₀ = 1`, then `b(t) → ḡ(1) / ∑_{s ≥ 1} s k(s)`. When the mean age
`∑_{s ≥ 1} s k(s)` is infinite, `meanAge k = 0` and the quotient is `0`, the limit of `b`. The case
of a finite mean age is `tendsto_of_critical`, proved from the key renewal theorem of
`MathlibExt.Probability.Renewal`; the case of an infinite mean age is the statement here.

Source: Boldin–Diekmann–Metz (2024), Theorem 2.1. -/
theorem_wanted feller_critical {k g b : ℕ → ℝ} (hk : IsRenewalKernel k)
    (hg₀ : ∀ t, 0 ≤ g t) (hg : Summable g) (hb : RenewalEq k g b) (hR : R₀ k = 1) :
    Tendsto b atTop (𝓝 (gbar g 1 / meanAge k))

/-- **Feller's renewal theorem, `ℛ₀ > 1`.** If `k` satisfies A1–A3, `g ≥ 0` is summable and `b`
solves the renewal equation with `ℛ₀ > 1`, then the Euler–Lotka equation `k̄(ρ) = 1` has a unique
positive real root `ρ`, with `ρ > 1`, and `ρ^{-t} b(t) → ḡ(ρ) / ∑_{s ≥ 1} s k(s) ρ^{-s}`. The limit
for a finite tilted mean age is `tendsto_of_supercritical`, proved from the tilted key renewal
theorem of `MathlibExt.Probability.Renewal`; the existence and uniqueness of `ρ`, `ρ > 1` and the
case of an infinite tilted mean age are the statement here.

Source: Boldin–Diekmann–Metz (2024), Theorem 2.1. -/
theorem_wanted feller_supercritical {k g b : ℕ → ℝ} (hk : IsRenewalKernel k)
    (hg₀ : ∀ t, 0 ≤ g t) (hg : Summable g) (hb : RenewalEq k g b) (hR : 1 < R₀ k) :
    (∃! ρ : ℝ, 0 < ρ ∧ kbar k ρ = 1) ∧
      ∀ ρ : ℝ, 0 < ρ → kbar k ρ = 1 →
        1 < ρ ∧ Tendsto (fun t : ℕ => (ρ⁻¹) ^ t * b t) atTop (𝓝 (gbar g ρ / meanAgeAt k ρ))

/-- **Thieme's renewal theorem for systems.** Let `K` with the resolvent `R` satisfy A4–A7, let the
input `G ≥ 0` be bounded and `B` solve the renewal equation `B(t) = ∑_{s=1}^t K(s) B(t - s) + G(t)`,
and let `ℛ₀ = r(K̄(1)) > 1`, `r` the spectral radius. Then the Euler–Lotka equation
`r(K̄(ρ)) = 1` (`IsEulerLotkaRoot`: `ρ > 0`, the series of `K̄(ρ)` converges and the spectral radius
is `1`) has a unique solution `ρ`, with `ρ > 1`; `K̄(ρ)` has a positive right
eigenvector `Φ` with `∑ Φ = 1` (`‖Φ‖₁ = 1`) and a positive left eigenvector `Ψ` with `Ψ Φ = 1` for
the eigenvalue `1`; and for every such pair
`ρ^{-t} B(t) → c Φ`, `c = Ψ Ḡ(ρ) / (Ψ (∑_{s ≥ 1} s ρ^{-s} K(s)) Φ)`. The boundedness `‖G(t)‖ ≤ M`
is that of the entries.

Source: Boldin–Diekmann–Metz (2024), Theorem 2.5, with the range of `ρ` and the case `ℛ₀ = 1`
corrected as on the page (the source prints `1 < ρ < ℛ₀` or `ρ = 1 = ℛ₀`, which misses
`ρ = ℛ₀ > 1`). -/
theorem_wanted thieme_supercritical {m : ℕ} {K R : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {G B : ℕ → Fin m → ℝ} (hK : IsSystemKernel K R) (hG₀ : ∀ t i, 0 ≤ G t i)
    (hGM : ∃ M : ℝ, ∀ t i, |G t i| ≤ M) (hB : SystemRenewalEq K G B)
    (hR : 1 < radiusKbar K 1) :
    (∃! ρ : ℝ, IsEulerLotkaRoot K ρ) ∧
      ∀ ρ : ℝ, IsEulerLotkaRoot K ρ →
        1 < ρ ∧
        (∃ Φ Ψ : Fin m → ℝ, (∀ i, 0 < Φ i) ∧ Kbar K ρ *ᵥ Φ = Φ ∧ ∑ i, Φ i = 1 ∧
          (∀ i, 0 < Ψ i) ∧ Ψ ᵥ* Kbar K ρ = Ψ ∧ Ψ ⬝ᵥ Φ = 1) ∧
        ∀ Φ Ψ : Fin m → ℝ, (∀ i, 0 < Φ i) → Kbar K ρ *ᵥ Φ = Φ → ∑ i, Φ i = 1 →
          (∀ i, 0 < Ψ i) → Ψ ᵥ* Kbar K ρ = Ψ → Ψ ⬝ᵥ Φ = 1 →
          Tendsto (fun t : ℕ => (ρ⁻¹) ^ t • B t) atTop
            (𝓝 (((Ψ ⬝ᵥ Gbar G ρ) / (Ψ ⬝ᵥ (meanAgeMatrix K ρ *ᵥ Φ))) • Φ))

end WantedExt.Biology.Ecology.DiscreteRenewalWanted
