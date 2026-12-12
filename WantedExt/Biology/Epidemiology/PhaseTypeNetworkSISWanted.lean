/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.PhaseTypeNetworkSIS

/-!
# Decay-rate bound for networked SIS with phase-type transmission and recovery times

Ogura and Preciado bound the exponential decay rate `λ` of the expected number of infected nodes
of the SIS process on an undirected graph with adjacency matrix `A`, when the transmission times
(between the infection attempts of an infected node on a neighbour) follow a phase-type
distribution `(φ, T)` and the recovery times a phase-type distribution `(ψ, R)`. The model is
the Markov chain of `Domains.Biology.Epidemiology.PhaseTypeNetworkSIS`, the representation of
Theorem 4.3 and Corollary 4.6 of the source. The statements below are:

* `neg_spectralAbscissa_le_decayRate`: `λ ≥ -η(𝒜)` for the matrix `𝒜` of size `n p q`
  (Theorem 5.2);
* `exists_exponentialDecay_of_spectralAbscissa_neg`: if `η(𝒜) < 0`, the expected number of
  infected nodes decays exponentially from every initially infected set;
* `neg_spectralAbscissa_exponentialTransmission_le_decayRate`: for exponential transmission times
  of rate `β`, `λ ≥ -η(β A ⊗ (ψ 1_qᵀ) + I_n ⊗ Rᵀ)` (Corollary 5.3);
* `neg_spectralAbscissa_exponential_le_decayRate`: for exponential transmission and recovery
  times of rates `β` and `δ`, `λ ≥ -η(β A - δ I)`, the classical Markovian bound (Corollary 5.5).

The page also recalls that the exact decay rate is `λ = -r`, where `r` is the largest real part of
the nonzero eigenvalues of the generator of the exact chain (Proposition 5.1). That is not stated
here, because the equality fails without a reachability assumption that the source does not make:
for a single node (no edge) whose recovery time is `(ψ, R)` with `ψ = (1, 0)` and
`R = diag (-1, -1/100)`, the second phase is never entered, so `λ = 1`, while `r = -1/100`. Only
the inequality `λ ≥ -r` holds in general.

## References

* M. Ogura and V. M. Preciado, *Stability of SIS spreading processes in networks with
  non-Markovian transmission and recovery*, IEEE Transactions on Control of Network Systems 7
  (2020) 349–359, doi:10.1109/TCNS.2019.2905131 (arXiv:1606.08518): Definitions 3.1 and 3.3,
  Assumption 3.4, Theorem 4.3, Corollary 4.6, Proposition 5.1, Theorem 5.2 and
  Corollaries 5.3–5.5.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PhaseTypeNetworkSISWanted

open Domains.Biology.Epidemiology.PhaseTypeNetworkSIS

/-- **The decay-rate bound** (Ogura and Preciado, Theorem 5.2). On an undirected, unweighted
graph with adjacency matrix `A`, with phase-type transmission times `(φ, T)` and recovery times
`(ψ, R)`, the exponential decay rate of the expected number of infected nodes is at least
`-η(𝒜)`, where `η` is the spectral abscissa and
`𝒜 = (φ bᵀ) ⊗ A ⊗ (ψ 1_qᵀ) + I_{np} ⊗ Rᵀ + (Tᵀ + φ bᵀ) ⊗ I_{nq}`, `b = -T 1`
(`boundMatrix`).

Source: M. Ogura and V. M. Preciado, "Stability of SIS spreading processes in networks with
non-Markovian transmission and recovery", IEEE Transactions on Control of Network Systems 7
(2020) 349–359, Theorem 5.2 (doi:10.1109/TCNS.2019.2905131, arXiv:1606.08518). -/
theorem_wanted neg_spectralAbscissa_le_decayRate {n p q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsAdjacency A) (Φ : PhaseType p) (Ψ : PhaseType q) :
    ((-spectralAbscissa (boundMatrix A Φ Ψ) : ℝ) : EReal) ≤ decayRate A Φ Ψ

/-- **Exponential extinction in expectation.** If the spectral abscissa of `𝒜` is negative, the
infection dies out exponentially fast in expectation: there is a rate `c > 0` such that for every
initially infected set `V₀` the expected number of infected nodes at time `t ≥ 0` is at most
`C e^{-c t}` for a constant `C`.

Source: M. Ogura and V. M. Preciado, "Stability of SIS spreading processes in networks with
non-Markovian transmission and recovery", IEEE Transactions on Control of Network Systems 7
(2020) 349–359, Theorem 5.2 and Definition 3.3 (doi:10.1109/TCNS.2019.2905131,
arXiv:1606.08518). -/
theorem_wanted exists_exponentialDecay_of_spectralAbscissa_neg {n p q : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsAdjacency A) (Φ : PhaseType p) (Ψ : PhaseType q)
    (h : spectralAbscissa (boundMatrix A Φ Ψ) < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ V₀ : Finset (Fin n), ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      expectedInfected A Φ Ψ V₀ t ≤ C * Real.exp (-c * t)

/-- **Exponential transmission times** (Ogura and Preciado, Corollary 5.3). If the transmission
times are exponential with rate `β`, the exponential decay rate is at least
`-η(β A ⊗ (ψ 1_qᵀ) + I_n ⊗ Rᵀ)`.

Source: M. Ogura and V. M. Preciado, "Stability of SIS spreading processes in networks with
non-Markovian transmission and recovery", IEEE Transactions on Control of Network Systems 7
(2020) 349–359, Corollary 5.3 (doi:10.1109/TCNS.2019.2905131, arXiv:1606.08518). -/
theorem_wanted neg_spectralAbscissa_exponentialTransmission_le_decayRate {n q : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsAdjacency A) {β : ℝ} (hβ : 0 < β)
    (Ψ : PhaseType q) :
    ((-spectralAbscissa (exponentialTransmissionMatrix β A Ψ) : ℝ) : EReal) ≤
      decayRate A (PhaseType.exponential β hβ) Ψ

/-- **Exponential transmission and recovery times** (the classical Markovian bound; Ogura and
Preciado, Corollary 5.5, after Ganesh, Massoulié and Towsley and Preciado et al.). If the
transmission and recovery times are exponential with rates `β` and `δ`, the exponential decay
rate is at least `-η(β A - δ I)`.

Source: M. Ogura and V. M. Preciado, "Stability of SIS spreading processes in networks with
non-Markovian transmission and recovery", IEEE Transactions on Control of Network Systems 7
(2020) 349–359, Corollary 5.5 (doi:10.1109/TCNS.2019.2905131, arXiv:1606.08518). -/
theorem_wanted neg_spectralAbscissa_exponential_le_decayRate {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsAdjacency A) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ((-spectralAbscissa (β • A - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) : ℝ) : EReal) ≤
      decayRate A (PhaseType.exponential β hβ) (PhaseType.exponential δ hδ)

end WantedExt.Biology.Epidemiology.PhaseTypeNetworkSISWanted
