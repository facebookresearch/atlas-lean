/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.FiniteEnsembles
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Fermi–Dirac occupation of independent modes -/

open Filter Topology

namespace WantedExt.Physics

open Real

/-- Let `K` be a finite set of one-particle modes with energies `ε : K → ℝ`, let `β > 0` and
`μ : ℝ`. A configuration is `n : K → Fin 2`, with `n k` the occupation of mode `k`, particle number
`N n = ∑ k, n k` and energy `E n = ∑ k, n k * ε k`. Put `w n = exp (-β * (E n - μ * N n))`,
`Ξ = ∑ n, w n` and `P n = w n / Ξ`, that is, `Ξ` and `P` are the partition function
`Chemistry.FiniteEnsembles.partitionFunction` and the Boltzmann probabilities
`Chemistry.FiniteEnsembles.boltzmannProb` of the energy `E n - μ * N n` at inverse temperature `β`,
and let the Fermi–Dirac function be
`f ε = 1 / (exp (β * (ε - μ)) + 1)`. Then:

1. `Ξ = ∏ k, (1 + exp (-β * (ε k - μ)))`;
2. the occupations are independent under `P`, each equal to one with probability `f (ε k)`:
   `P n = ∏ k, (if n k = 1 then f (ε k) else 1 - f (ε k))` for every `n`, and the probability that
   `n k = 1` is `f (ε k)`;
3. `⟨N⟩ = ∑ k, f (ε k) = β⁻¹ * d/dμ (log Ξ)`, `⟨E⟩ = ∑ k, ε k * f (ε k)`, and
   `Var (n k) = f (ε k) * (1 - f (ε k)) = -β⁻¹ * f' (ε k)`, with `f'` the derivative of `f` in `ε`;
4. `0 < f < 1`, `f μ = 1 / 2`, `f` is strictly decreasing, and as `β → ∞` with `μ` fixed,
   `f ε → 1` for `ε < μ` and `f ε → 0` for `ε > μ`.

The averages are `P`-expectations. That at most one particle occupies a mode is the exclusion
principle. Whether a real gas behaves this way is an empirical question that the statement does not
address.

Source: "Fermi–Dirac statistics", Wikipedia, section "Grand canonical ensemble" (revision
1383119416). The originals, E. Fermi, *Zur Quantelung des idealen einatomigen Gases*, Zeitschrift
für Physik 36 (1926), 902–912, and P. A. M. Dirac, *On the theory of quantum mechanics*, Proceedings
of the Royal Society A 112 (1926), 661–677, are cited for attribution only and were not
consulted. -/
public theorem_wanted fermiDirac_occupation {K : Type*} [Fintype K] [DecidableEq K]
    (ε : K → ℝ) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    let N : (K → Fin 2) → ℝ := fun n => ∑ k, ((n k : ℕ) : ℝ)
    let E : (K → Fin 2) → ℝ := fun n => ∑ k, ((n k : ℕ) : ℝ) * ε k
    let Ξ : ℝ → ℝ := fun μ' =>
      Chemistry.FiniteEnsembles.partitionFunction (fun n => E n - μ' * N n) β
    let P : (K → Fin 2) → ℝ :=
      Chemistry.FiniteEnsembles.boltzmannProb (fun n => E n - μ * N n) β
    let f : ℝ → ℝ := fun x => 1 / (exp (β * (x - μ)) + 1)
    Ξ μ = ∏ k, (1 + exp (-β * (ε k - μ))) ∧
    ((∀ n, P n = ∏ k, if n k = 1 then f (ε k) else 1 - f (ε k)) ∧
      ∀ k, ∑ n ∈ Finset.univ.filter (fun n : K → Fin 2 => n k = 1), P n = f (ε k)) ∧
    (∑ n, P n * N n = ∑ k, f (ε k) ∧ ∑ k, f (ε k) = β⁻¹ * deriv (fun μ' => log (Ξ μ')) μ ∧
      ∑ n, P n * E n = ∑ k, ε k * f (ε k) ∧
      ∀ k, ∑ n, P n * ((n k : ℕ) : ℝ) ^ 2 - (∑ n, P n * ((n k : ℕ) : ℝ)) ^ 2 =
          f (ε k) * (1 - f (ε k)) ∧ f (ε k) * (1 - f (ε k)) = -β⁻¹ * deriv f (ε k)) ∧
    ((∀ x, 0 < f x ∧ f x < 1) ∧ f μ = 1 / 2 ∧ StrictAnti f ∧
      (∀ x < μ, Tendsto (fun b : ℝ => 1 / (exp (b * (x - μ)) + 1)) atTop (𝓝 1)) ∧
      (∀ x, μ < x → Tendsto (fun b : ℝ => 1 / (exp (b * (x - μ)) + 1)) atTop (𝓝 0)))

end WantedExt.Physics
