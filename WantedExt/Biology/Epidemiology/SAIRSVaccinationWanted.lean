/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SAIRSVaccination
public import Mathlib.Order.LiminfLimsup

/-!
# Asymptotic stability in the vaccinated SAIRS model

Source: S. Ottaviano, M. Sensi and S. Sottile, *Global stability of SAIRS epidemic models*,
Nonlinear Analysis: Real World Applications 65 (2022), 103501, doi:10.1016/j.nonrwa.2021.103501.
Numbering below follows arXiv:2109.05122. The state is ordered `(S,A,I,R)`; Definition 6 uses
only `S,A,I` in the persistence bound. The boundary is included for the disease-free result but
not for attraction to the endemic equilibrium. The unconditional endemic claim in Conjecture 15
is not one of these theorems.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace SAIRSVaccination

/-- **Disease-free stability threshold** (Ottaviano–Sensi–Sottile, Theorems 4, 5 and 16).
Assume `βA, βI, α, δA, δI, μ > 0` and `γ, ν ≥ 0`. The disease-free state is Lyapunov stable
and attracts the whole closed simplex when `R₀ < 1`,
or when `ν = 0` and `R₀ = 1`. For `R₀ > 1` it is not Lyapunov stable relative to the simplex. -/
theorem_wanted diseaseFree_stability_threshold (p : Rates) :
    ((reproductionNumber p < 1 ∨ (p.ν = 0 ∧ reproductionNumber p = 1)) →
      StableOn p (diseaseFree p) simplex ∧ AttractsOn p (diseaseFree p) simplex) ∧
    (1 < reproductionNumber p → ¬ StableOn p (diseaseFree p) simplex)

/-- **Uniform persistence** (Ottaviano–Sensi–Sottile, Definition 6 and Theorem 8).
Assume `βA, βI, α, δA, δI, μ > 0` and `γ, ν ≥ 0`. If `R₀ > 1`, there is one `0 < ε < 1` such that
each of `S,A,I` has limit inferior at least `ε` along every forward solution starting in the
relative interior. -/
theorem_wanted uniformPersistence (p : Rates) (h : 1 < reproductionNumber p) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ → State, x 0 ∈ positiveSimplex →
      IsIntegralCurveOn x (fun _ => field p) (Ici 0) →
      ∀ j : Fin 3, ε ≤ liminf (fun t => x t j.castSucc) atTop

/-- **Local asymptotic stability of the endemic equilibrium** (Ottaviano–Sensi–Sottile,
Theorem 10). Assume `βA, βI, α, δA, δI, μ > 0` and `γ, ν ≥ 0`. If `R₀ > 1`, the endemic state
is Lyapunov stable in the relative interior and
attracts a neighborhood of itself in that interior. -/
theorem_wanted endemic_locallyAsymptoticallyStable (p : Rates) (h : 1 < reproductionNumber p) :
    StableOn p (endemic p) positiveSimplex ∧
      ∃ r > 0, AttractsOn p (endemic p) (positiveSimplex ∩ Metric.ball (endemic p) r)

/-- **Global asymptotic stability of the endemic equilibrium** (Ottaviano–Sensi–Sottile,
Theorems 11, 12 and 14). Assume `βA, βI, α, δA, δI, μ > 0` and `γ, ν ≥ 0`. If `R₀ > 1`,
the endemic state is Lyapunov stable and attracts the
relative interior under any of three sufficient conditions: `γ = 0`; both `βA = βI` and
`δA = δI`; or the strict inequality `βA < δI`. -/
theorem_wanted endemic_globallyAsymptoticallyStable (p : Rates) (h : 1 < reproductionNumber p)
    (hcase : p.γ = 0 ∨ (p.βA = p.βI ∧ p.δA = p.δI) ∨ p.βA < p.δI) :
    StableOn p (endemic p) positiveSimplex ∧ AttractsOn p (endemic p) positiveSimplex

end SAIRSVaccination
