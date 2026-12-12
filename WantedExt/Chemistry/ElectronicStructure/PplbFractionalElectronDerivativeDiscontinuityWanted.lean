/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Domains.Chemistry.ElectronicStructure.ElectronicStructureModels

/-! # Perdew–Parr–Levy–Balduz piecewise linearity and derivative discontinuity -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

/-- The lower convex envelope of `n ↦ E n` on `ℕ₀` evaluated at `M ≥ 0`:
`inf {∑ₙ pₙ Eₙ : pₙ ≥ 0, ∑ₙ pₙ = 1, ∑ₙ n pₙ = M}`. -/
def lowerConvexEnvelope (E : ℕ → ℝ) (M : ℝ) : ℝ :=
  sInf {S : ℝ | ∃ p : ℕ → ℝ, (∀ n : ℕ, 0 ≤ p n) ∧ HasSum p 1 ∧
    HasSum (fun n : ℕ => (n : ℝ) * p n) M ∧ Summable (fun n : ℕ => p n * E n) ∧
    S = ∑' n : ℕ, p n * E n}

/-- A number-conserving Fock-space ensemble `Γ = ⊕ₙ ∑ⱼ w(n, j) |Ψ(n, j)⟩⟨Ψ(n, j)|` with
average electron number `M`: weights `w ≥ 0` of total mass `1`, mean number `∑ n w(n, j) = M`,
admissible `n`-electron states `Ψ(n, j)` and finite energy
`Tr(H Γ) = ∑ w(n, j) ⟨Ψ(n, j), Hₙ Ψ(n, j)⟩`, with `Hₙ` the clamped-nuclei Hamiltonian of `n`
electrons including nuclear repulsion. Every density matrix commuting with the number operator
and of finite energy has such a representation. -/
def IsFockEnsemble (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position) (M : ℝ)
    (w : ℕ → ℕ → ℝ) (Ψ : (n : ℕ) → ℕ → (Fin n → Fin q) → (Fin n → Position) → ℂ)
    (G : (n : ℕ) → ℕ → (Fin n → Fin q) → (Fin n × Fin 3) → (Fin n → Position) → ℂ) : Prop :=
  (∀ n j, 0 ≤ w n j) ∧ HasSum (fun p : ℕ × ℕ => w p.1 p.2) 1 ∧
    HasSum (fun p : ℕ × ℕ => (p.1 : ℝ) * w p.1 p.2) M ∧
    (∀ n j, IsAdmissibleState q n (Ψ n j) (G n j)) ∧
    Summable (fun p : ℕ × ℕ => w p.1 p.2 *
      manyBodyEnergy (fun x => -nuclearPotential Z R x) (nuclearRepulsion Z R)
        (Ψ p.1 p.2) (G p.1 p.2))

/-- The ensemble ground-state energy `𝓔(M)` at fractional electron number `M ≥ 0`: the infimum
of `Tr(H Γ)` over number-conserving Fock-space ensembles with mean electron number `M`. -/
def ensembleEnergy (q : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position) (M : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ w Ψ G, IsFockEnsemble q Z R M w Ψ G ∧
    E = ∑' p : ℕ × ℕ, w p.1 p.2 *
      manyBodyEnergy (fun x => -nuclearPotential Z R x) (nuclearRepulsion Z R)
        (Ψ p.1 p.2) (G p.1 p.2)}

/-- PPLB, part 1. Hartree atomic units, `q ≥ 1` spin states, `K ≥ 1` clamped nuclei with
charges `Zₖ > 0` at distinct `Rₖ`, `Eₙ = inf spec Hₙ` (nuclear repulsion included, `E₀ = U`).
For every `M ≥ 0`, `𝓔(M)` equals the lower convex envelope of `n ↦ Eₙ` at `M`; in particular
`𝓔` is convex and nonincreasing on `[0, ∞)`.

Sources: J. P. Perdew, R. G. Parr, M. Levy and J. L. Balduz, *Density-Functional Theory for
Fractional Particle Number: Derivative Discontinuities of the Energy*, Physical Review Letters
49 (1982), no. 23, 1691–1694, https://doi.org/10.1103/physrevlett.49.1691. -/
public theorem_wanted ensembleEnergy_eq_lowerConvexEnvelope (q : ℕ) (hq : 1 ≤ q) (K : ℕ)
    (hK : 1 ≤ K) (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → Position)
    (hR : Function.Injective R) :
    (∀ M : ℝ, 0 ≤ M →
      ensembleEnergy q Z R M = lowerConvexEnvelope (fun n => clampedNucleiEnergy q n Z R) M) ∧
    ConvexOn ℝ (Set.Ici 0) (ensembleEnergy q Z R) ∧
    AntitoneOn (ensembleEnergy q Z R) (Set.Ici 0)

/-- PPLB, part 2. Under the hypotheses of part 1, let `N ≥ 1` and suppose `𝓔(n) = Eₙ` for
`n ∈ {N - 1, N, N + 1}`. Then for `ω ∈ [0, 1]`,
`𝓔(N - 1 + ω) = (1 - ω) E_{N-1} + ω E_N` and `𝓔(N + ω) = (1 - ω) E_N + ω E_{N+1}`; the
one-sided derivatives at `N` are `𝓔'(N⁻) = E_N - E_{N-1} = -I_N` and
`𝓔'(N⁺) = E_{N+1} - E_N = -A_N`, and the jump `I_N - A_N ≥ 0` is the fundamental gap.

Sources: J. P. Perdew, R. G. Parr, M. Levy and J. L. Balduz, *Density-Functional Theory for
Fractional Particle Number: Derivative Discontinuities of the Energy*, Physical Review Letters
49 (1982), no. 23, 1691–1694, https://doi.org/10.1103/physrevlett.49.1691. -/
public theorem_wanted pplb_piecewise_linear (q : ℕ) (hq : 1 ≤ q) (K : ℕ) (hK : 1 ≤ K)
    (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → Position) (hR : Function.Injective R)
    (N : ℕ) (hN : 1 ≤ N)
    (hm : ensembleEnergy q Z R ((N : ℝ) - 1) = clampedNucleiEnergy q (N - 1) Z R)
    (h0 : ensembleEnergy q Z R N = clampedNucleiEnergy q N Z R)
    (hp : ensembleEnergy q Z R ((N : ℝ) + 1) = clampedNucleiEnergy q (N + 1) Z R) :
    (∀ ω : ℝ, 0 ≤ ω → ω ≤ 1 →
      ensembleEnergy q Z R ((N : ℝ) - 1 + ω) =
        (1 - ω) * clampedNucleiEnergy q (N - 1) Z R + ω * clampedNucleiEnergy q N Z R ∧
      ensembleEnergy q Z R ((N : ℝ) + ω) =
        (1 - ω) * clampedNucleiEnergy q N Z R + ω * clampedNucleiEnergy q (N + 1) Z R) ∧
    HasDerivWithinAt (ensembleEnergy q Z R)
      (clampedNucleiEnergy q N Z R - clampedNucleiEnergy q (N - 1) Z R) (Set.Iic (N : ℝ)) N ∧
    HasDerivWithinAt (ensembleEnergy q Z R)
      (clampedNucleiEnergy q (N + 1) Z R - clampedNucleiEnergy q N Z R) (Set.Ici (N : ℝ)) N ∧
    0 ≤ (clampedNucleiEnergy q (N - 1) Z R - clampedNucleiEnergy q N Z R) -
      (clampedNucleiEnergy q N Z R - clampedNucleiEnergy q (N + 1) Z R)

/-- PPLB, the convex case. Under the hypotheses of part 1, if `n ↦ Eₙ` is convex
(`E_{n+1} - E_n ≤ E_{n+2} - E_{n+1}` for all `n`), then `𝓔(n) = Eₙ` for every `n`, so part 2
applies at every `N ≥ 1`.

Sources: J. P. Perdew, R. G. Parr, M. Levy and J. L. Balduz, *Density-Functional Theory for
Fractional Particle Number: Derivative Discontinuities of the Energy*, Physical Review Letters
49 (1982), no. 23, 1691–1694, https://doi.org/10.1103/physrevlett.49.1691. -/
public theorem_wanted ensembleEnergy_natCast_of_convex (q : ℕ) (hq : 1 ≤ q) (K : ℕ)
    (hK : 1 ≤ K) (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → Position)
    (hR : Function.Injective R)
    (hconv : ∀ n : ℕ, clampedNucleiEnergy q (n + 1) Z R - clampedNucleiEnergy q n Z R ≤
      clampedNucleiEnergy q (n + 2) Z R - clampedNucleiEnergy q (n + 1) Z R) :
    ∀ n : ℕ, ensembleEnergy q Z R n = clampedNucleiEnergy q n Z R

end WantedExt.Chemistry.ElectronicStructure
