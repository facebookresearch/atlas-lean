/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.KilledBirthDeathSpectrumWanted

open Filter MeasureTheory
open scoped BigOperators Topology

/-- The rate `K * f (n / K)` at population `n` for carrying capacity `K` (the birth rate for
`f = b`, the death rate for `f = d`). The process uses `K > 0`; real division is totalized at
`K = 0`. -/
noncomputable def populationRate (f : ℝ → ℝ) (K n : ℕ) : ℝ :=
  (K : ℝ) * f ((n : ℝ) / (K : ℝ))

/-- The reversible weight at population `n + 1`, including the weight `1 / μ₁` at `n = 0`.
The index `n` represents positive population `n + 1`. -/
noncomputable def populationWeight (b d : ℝ → ℝ) (K n : ℕ) : ℝ :=
  (∏ i ∈ Finset.range n, populationRate b K (i + 1)) /
    (∏ i ∈ Finset.range (n + 1), populationRate d K (i + 1))

/-- The killed generator on positive populations, with index `n` representing population
`n + 1`. The missing predecessor at `n = 0` has value zero, implementing killing at extinction. -/
noncomputable def killedAction (b d : ℝ → ℝ) (K : ℕ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  populationRate b K (n + 1) * (v (n + 1) - v n) +
    populationRate d K (n + 1) * ((if n = 0 then 0 else v (n - 1)) - v n)

/-- Ordinary real ℓ², used as coordinates for weighted ℓ² through
`u n = sqrt (populationWeight b d K n) * v n`. -/
abbrev PopulationHilbert := lp (fun _ : ℕ => ℝ) 2

/-- The graph of the closed killed generator, transported from weighted ℓ² to ordinary ℓ².
It is the closure in the product Hilbert space of the graph on finitely supported sequences.
Thus its first-coordinate projection specifies the operator domain. Under positive rates the
coordinate transformation is unitary; no bounded-operator realization is imposed. -/
noncomputable def killedGraph (b d : ℝ → ℝ) (K : ℕ) :
    Set (PopulationHilbert × PopulationHilbert) :=
  closure {z | (Function.support (fun n => z.1 n)).Finite ∧
    ∀ n, z.2 n = Real.sqrt (populationWeight b d K n) *
      killedAction b d K
        (fun i => z.1 i / Real.sqrt (populationWeight b d K i)) n}

/-- `ρ` lists precisely the negatives of the eigenvalues of the closed killed generator,
in strictly increasing order. Every listed value is positive, and the graph condition includes
the operator domain. -/
def IsKilledEigenvalueEnumeration (b d : ℝ → ℝ) (K : ℕ) (ρ : ℕ → ℝ) : Prop :=
  StrictMono ρ ∧ (∀ j, 0 < ρ j) ∧
    ∀ r : ℝ, (∃ u : PopulationHilbert, u ≠ 0 ∧
      (u, (-r) • u) ∈ killedGraph b d K) ↔ ∃ j, ρ j = r

/-- The nondecreasing enumeration of `a * ℕ` and `c * ℕ_{>0}` with multiplicity.
The disjoint branch indices make a common value occur twice. -/
def IsLimitEnumeration (a c : ℝ) (η : ℕ → ℝ) : Prop :=
  η 0 = 0 ∧ Monotone η ∧
    ∃ e : ℕ ≃ (ℕ ⊕ ℕ), ∀ j, η j =
      match e j with
      | Sum.inl n => a * (n : ℝ)
      | Sum.inr n => c * ((n : ℝ) + 1)

/-- The potential `H(x) = ∫_{xstar}^{x} log (d s / b s) ds`, normalised by `H(xstar) = 0`. -/
noncomputable def potential (b d : ℝ → ℝ) (xstar x : ℝ) : ℝ :=
  ∫ s in xstar..x, Real.log (d s / b s)

/-- **Large-population limit of the spectrum of a killed birth–death process.**
Under the standing assumptions of Section 2 of the source: `b(0) = d(0) = 0`; the per-capita
rates `b(x)/x` and `d(x)/x` are positive and increasing for `x > 0` and, extended at `0` by
their limits `bzero = b'(0)` and `dzero = d'(0)`, twice differentiable on `[0, ∞)`;
`b/d → 0` at infinity; `b'(0) > d'(0) > 0`; `xstar > 0` is the unique positive equilibrium
`b(xstar) = d(xstar)`, and it is transverse; `1/d` is integrable on `[xstar/2, ∞)`;
`d'/d - 1/x` is bounded above for `x > 0`; `log (d/b)` is strictly increasing for `x > 0`;
the potential `H` is three times differentiable on `[0, ∞)` with
`sup_{x ≥ 0} (1 + x²) |H'''(x)| < ∞`; and `log b(x) / x → 0`, `log d(x) / x → 0` at infinity.
For positive integer carrying capacity `K`, let `ρ K` enumerate the negatives of the
closed killed generator's eigenvalues. Then every fixed eigenvalue index converges to the
ordered union of `(d'(xstar) - b'(xstar)) * ℕ` and `(b'(0) - d'(0)) * ℕ_{>0}`, counting common
values twice. The closure is taken from finitely supported sequences in weighted ℓ².
Monotonicity is stated on the positive half-line, where it extends to `0` by continuity.
The capacity-zero values are totalized and do not affect the limit along `ℕ` at infinity.

Source: J.-R. Chazottes, P. Collet and S. Méléard, "Large population limit of the spectrum
of killed birth-and-death processes", Journal of Functional Analysis 285 (2023), 110092,
https://doi.org/10.1016/j.jfa.2023.110092; arXiv:2204.10748, Section 2 and Theorem 1.2. -/
public theorem_wanted eigenvalues_tendsto (b d : ℝ → ℝ) (xstar bzero dzero : ℝ)
    (ρ : ℕ → ℕ → ℝ) (η : ℕ → ℝ)
    (hb_zero : b 0 = 0) (hd_zero : d 0 = 0)
    (hb_positive : ∀ x > 0, 0 < b x / x)
    (hd_positive : ∀ x > 0, 0 < d x / x)
    (hb_differentiable : ∀ m : ℕ, m < 2 →
      DifferentiableOn ℝ (iteratedDerivWithin m (fun x => if x = 0 then bzero else b x / x)
        (Set.Ici 0)) (Set.Ici 0))
    (hd_differentiable : ∀ m : ℕ, m < 2 →
      DifferentiableOn ℝ (iteratedDerivWithin m (fun x => if x = 0 then dzero else d x / x)
        (Set.Ici 0)) (Set.Ici 0))
    (hb_monotone : MonotoneOn (fun x => b x / x) (Set.Ioi 0))
    (hd_monotone : MonotoneOn (fun x => d x / x) (Set.Ioi 0))
    (h_ratio : Tendsto (fun x => b x / d x) atTop (𝓝 0))
    (hb_deriv_zero : HasDerivWithinAt b bzero (Set.Ici 0) 0)
    (hd_deriv_zero : HasDerivWithinAt d dzero (Set.Ici 0) 0)
    (h_repelling : 0 < dzero ∧ dzero < bzero)
    (h_xstar : 0 < xstar) (h_equilibrium : b xstar = d xstar)
    (h_unique : ∀ x > 0, b x = d x → x = xstar)
    (h_transverse : deriv b xstar ≠ deriv d xstar)
    (h_integrable : IntegrableOn (fun x => 1 / d x) (Set.Ici (xstar / 2)))
    (h_death_bound : ∃ C : ℝ, ∀ x > 0, deriv d x / d x - 1 / x ≤ C)
    (h_log_monotone : StrictMonoOn (fun x => Real.log (d x / b x)) (Set.Ioi 0))
    (h_potential_differentiable : ∀ m : ℕ, m < 3 →
      DifferentiableOn ℝ
        (iteratedDerivWithin m (potential b d xstar) (Set.Ici 0)) (Set.Ici 0))
    (h_potential_bound : ∃ C : ℝ, ∀ x ≥ 0,
      (1 + x ^ 2) * |iteratedDerivWithin 3 (potential b d xstar) (Set.Ici 0) x| ≤ C)
    (h_log_birth : Tendsto (fun x => Real.log (b x) / x) atTop (𝓝 0))
    (h_log_death : Tendsto (fun x => Real.log (d x) / x) atTop (𝓝 0))
    (h_spectrum : ∀ K : ℕ, 0 < K → IsKilledEigenvalueEnumeration b d K (ρ K))
    (h_limit : IsLimitEnumeration (deriv d xstar - deriv b xstar) (bzero - dzero) η) :
    ∀ j : ℕ, Tendsto (fun K : ℕ => ρ K j) atTop (𝓝 (η j))

end WantedExt.Biology.KilledBirthDeathSpectrumWanted
