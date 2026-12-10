/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Non-equilibrium potentials of one-species birth–death reaction networks

Stationary-law existence, concentration asymptotics, and deterministic Lyapunov behavior.
-/

@[expose] public section

namespace WantedExt.Biology.NonEquilibriumPotentialWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.SystemsBiology
open Filter MeasureTheory
open scoped BigOperators

/-- The birth polynomial $b(u) = \sum_r \kappa_r u^{y_r}$, summed over the birth reactions
$y_r S \to (y_r + 1) S$ (product count one more than the source count $y_r$); reactions with the
same source add their rate constants. -/
noncomputable def birthPolynomial {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) : Polynomial ℝ := by
  classical
  exact ∑ r, if N.prod r () = N.src r () + 1 then
    Polynomial.monomial (N.src r ()) (κ r) else 0

/-- The death polynomial $d(u) = \sum_r \kappa_r u^{y_r}$, summed over the death reactions
$y_r S \to (y_r - 1) S$ (source count $y_r \ge 1$); reactions with the same source add their rate
constants. -/
noncomputable def deathPolynomial {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) : Polynomial ℝ := by
  classical
  exact ∑ r, if N.src r () = N.prod r () + 1 then
    Polynomial.monomial (N.src r ()) (κ r) else 0

/-- The unmodified birth rate at volume `V`, using the existing mass-action propensity.
The scaling `κ r * V / V ^ source` includes the zero-order rate `κ r * V`. -/
noncomputable def birthRate {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (V : ℝ) (i : ℕ) : ℝ := by
  classical
  exact ∑ r, if N.prod r () = N.src r () + 1 then
    propensity N (fun r => κ r * V / V ^ N.src r ()) r (fun _ => i) else 0

/-- The death rate $q^V_i = \sum_r \kappa_r V^{1 - y_r}\, i(i-1)\cdots(i - y_r + 1)$ at volume $V$
and count $i$, summed over the death reactions $y_r S \to (y_r - 1) S$, before the boundary
modification; the falling factorial is $0$ when $i < y_r$. -/
noncomputable def deathRate {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (V : ℝ) (i : ℕ) : ℝ := by
  classical
  exact ∑ r, if N.src r () = N.prod r () + 1 then
    propensity N (fun r => κ r * V / V ^ N.src r ()) r (fun _ => i) else 0

/-- On the half-line class, replace a missing birth at its lowest state by rate `1`.
All other birth rates retain stochastic mass-action scaling. -/
noncomputable def classBirthRate {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (V : ℝ) (i₀ i : ℕ) : ℝ :=
  if i = i₀ ∧ birthRate N κ V i = 0 then 1 else birthRate N κ V i

/-- Reflect the death rate at the fixed lowest state of the half-line class. -/
noncomputable def classDeathRate {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (V : ℝ) (i₀ i : ℕ) : ℝ :=
  if i ≤ i₀ then 0 else deathRate N κ V i

/-- A positive stationary probability law on `{i | i₀ ≤ i}`, extended by zero below it.
Detailed balance across every adjacent pair specifies stationarity for the reflected
birth–death generator; `HasSum` includes summability and normalization. -/
def IsStationary {ρ : Type*} [Fintype ρ] (N : ReactionNetwork Unit ρ)
    (κ : ρ → ℝ) (V : ℝ) (i₀ : ℕ) (π : ℕ → ℝ) : Prop :=
  (∀ i < i₀, π i = 0) ∧ (∀ i ≥ i₀, 0 < π i) ∧ HasSum π 1 ∧
    ∀ i ≥ i₀, π i * classBirthRate N κ V i₀ i =
      π (i + 1) * classDeathRate N κ V i₀ (i + 1)

/-- The logarithm of the deterministic birth-to-death ratio. Its value at zero uses
the totalized real logarithm; changing this endpoint value does not change the integrals. -/
noncomputable def logRatio {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (u : ℝ) : ℝ :=
  Real.log ((birthPolynomial N κ).eval u / (deathPolynomial N κ).eval u)

/-- The integral $\int_0^x \ln\big(b(u)/d(u)\big)\, du$ of the logarithm of the ratio of the birth
and death polynomials, from $0$ to $x$. -/
noncomputable def primitive {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, logRatio N κ u

/-- The function $x \mapsto -\int_{x_{\max}}^{x} \ln\big(b(u)/d(u)\big)\, du$ for a base point
$x_{\max}$. -/
noncomputable def potential {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (xMax x : ℝ) : ℝ :=
  -(∫ u in xMax..x, logRatio N κ u)

/-- **Non-equilibrium potential of a finite one-species birth–death network.**
Assume nonnegative rate constants, a positive birth and death reaction, and only unit
birth/death increments.
If the death degree is larger, or the degrees agree and the leading death coefficient
is larger, positive stationary laws exist for every positive volume. For any such family,
the potential `-log π / V` converges at every positive concentration along every sequence
of positive volumes tending to infinity and admissible counts divided by volume.
The limit is `potential N κ xMax`, where `xMax` maximizes `primitive` on `[0,∞)`.
It is nonincreasing along positive deterministic mass-action trajectories.

The finite reaction index and `hclass` make explicit the finite-network and irreducible
half-line assumptions. The lowest state `i₀` is fixed independently of volume: deaths
there are reflected and a missing birth is replaced by rate `1`. Interior rates are
unchanged. This specifies the permitted nonabsorbing boundary modification without
arbitrary volume-dependent boundary rates. No complex-balance assumption is made.
The degree/coefficient condition is sufficient; this declaration does not state whether it is
necessary.

Source: D. F. Anderson, G. Craciun, M. Gopalkrishnan and C. Wiuf,
"Lyapunov Functions, Stationary Distributions, and Non-equilibrium Potential for Reaction
Networks", Bulletin of Mathematical Biology 77 (2015), 1744–1767,
https://doi.org/10.1007/s11538-015-0102-8. Preprint arXiv:1410.4820, Definitions 1 and 5,
Section 4.1, Theorem 9 (with its existence assertion corrected to sufficiency),
https://doi.org/10.48550/arXiv.1410.4820. -/
theorem_wanted stationaryLaw_potential_limit {ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork Unit ρ) (κ : ρ → ℝ) (i₀ : ℕ)
    (hκ : ∀ r, 0 ≤ κ r)
    (hstep : ∀ r, N.prod r () = N.src r () + 1 ∨ N.src r () = N.prod r () + 1)
    (hbirth : ∃ r, 0 < κ r ∧ N.prod r () = N.src r () + 1)
    (hdeath : ∃ r, 0 < κ r ∧ N.src r () = N.prod r () + 1)
    (hclass : ∀ i, i₀ < i → 0 < birthRate N κ 1 i ∧ 0 < deathRate N κ 1 i)
    (hdominance : (birthPolynomial N κ).natDegree < (deathPolynomial N κ).natDegree ∨
      ((birthPolynomial N κ).natDegree = (deathPolynomial N κ).natDegree ∧
        (birthPolynomial N κ).leadingCoeff < (deathPolynomial N κ).leadingCoeff)) :
    (∀ V : ℝ, 0 < V → ∃ π : ℕ → ℝ, IsStationary N κ V i₀ π) ∧
    ∃ xMax : ℝ, 0 ≤ xMax ∧
      (∀ y : ℝ, 0 ≤ y → IntervalIntegrable (logRatio N κ) volume 0 y) ∧
      (∀ y : ℝ, 0 ≤ y → primitive N κ y ≤ primitive N κ xMax) ∧
      (∀ (π : ℝ → ℕ → ℝ), (∀ V : ℝ, 0 < V → IsStationary N κ V i₀ (π V)) →
        ∀ (V : ℕ → ℝ) (i : ℕ → ℕ) (x : ℝ),
          (∀ n, 0 < V n) → Tendsto V atTop atTop → (∀ n, i₀ ≤ i n) →
          0 < x → Tendsto (fun n => (i n : ℝ) / V n) atTop (nhds x) →
          Tendsto (fun n => -Real.log (π (V n) (i n)) / V n) atTop
            (nhds (potential N κ xMax x))) ∧
      (∀ x : ℝ, 0 < x →
        HasDerivAt (potential N κ xMax) (-logRatio N κ x) x ∧
          -logRatio N κ x * N.massActionField κ (fun _ => x) () ≤ 0) ∧
      (∀ (a b : ℝ) (trajectory : ℝ → ℝ), a ≤ b →
        (∀ t ∈ Set.Icc a b, 0 < trajectory t) →
        (∀ t ∈ Set.Icc a b,
          HasDerivAt trajectory (N.massActionField κ (fun _ => trajectory t) ()) t) →
        AntitoneOn (fun t => potential N κ xMax (trajectory t)) (Set.Icc a b))

end WantedExt.Biology.NonEquilibriumPotentialWanted
