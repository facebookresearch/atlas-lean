/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Invariance

/-!
# Stationary law of the four-site Bak–Sneppen model
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.BakSneppen

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- On a cycle of four sites, the state is a vector in $[0,1]^4$. Update a minimum-fitness site
and its two neighbours with independent draws from the uniform probability measure on $[0,1]$,
leaving the opposite site unchanged. The Lean model breaks ties by the least index.

The transition kernel has a unique invariant probability measure. With respect to Lebesgue
measure on $[0,1]^4$, its joint density is $\sum_{i=1}^4 q(x_i)$, and the marginal at any fixed
site has density $3/4 + q(x)$ with respect to Lebesgue measure on $[0,1]$. Both densities are
zero outside the indicated cube or interval. Here
$q(x) = \frac{3}{2}\frac{x(3-x(3-x))}{(3-x(3-x(3-x)))^2}$ for $0 \le x \le 1$.
Starting from any probability law on the cube, the law at each fixed site converges to that
marginal on every Borel set.

The source leaves ties unspecified and assumes an absolutely continuous initial law, under which
ties have probability zero; the source does not prove the uniqueness or the convergence for this
tie rule, or from initial laws that give ties positive probability. The source also omits the
technical details of its proof of Proposition 1, the uniform ergodicity from which it obtains
the uniqueness and the convergence.

Source: E. Schlemm, *Asymptotic fitness distribution in the Bak–Sneppen model of biological
evolution with four species*, J. Stat. Phys. 148 (2012), 191–203,
<https://doi.org/10.1007/s10955-012-0538-2>. Locators in arXiv:1207.0108v1:
§2, pp. 2–3, defining the update and discussing ties, Eq. (2.2) and Proposition 1
with its total-variation convergence consequence; §3, Proposition 4, Eq. (3.3) (p. 5),
and Theorem 1, Eqs. (3.4)–(3.5) (p. 6). -/
theorem_wanted fourSite_stationaryFitnessDistribution :
    let UnitInterval := Set.Icc (0 : ℝ) 1
    let State := Fin 4 → UnitInterval
    let minSite (x : State) : Fin 4 := by
      classical
      exact (Finset.univ.filter fun i => ∀ j, x i ≤ x j).min' (by
        obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hi j (Finset.mem_univ _)⟩⟩)
    let uniform : Measure UnitInterval := Measure.comap Subtype.val volume
    let coordinates (x : State) : Fin 4 → ℝ := fun i => (x i : ℝ)
    let q (x : ℝ) : ℝ := (3 / 2) * x * (3 - x * (3 - x)) / (3 - x * (3 - x * (3 - x))) ^ 2
    let marginal : Measure ℝ := (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (3 / 4 + q x))
    ∃ κ : Kernel State State, IsMarkovKernel κ ∧
      (∀ x, κ x = Measure.pi fun i => if i = minSite x + 2 then Measure.dirac (x i) else uniform) ∧
      ∃ μ : Measure State, IsProbabilityMeasure μ ∧ κ.Invariant μ ∧
        (∀ η : Measure State, IsProbabilityMeasure η → κ.Invariant η → η = μ) ∧
        μ.map coordinates = (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)).withDensity
          (fun x => ENNReal.ofReal (∑ i, q (x i))) ∧
        (∀ i : Fin 4, μ.map (fun x => (x i : ℝ)) = marginal) ∧
        ∀ (η : Measure State), IsProbabilityMeasure η → ∀ (i : Fin 4) (s : Set ℝ),
          MeasurableSet s → Filter.Tendsto
            (fun k => (((fun ρ : Measure State => ρ.bind κ)^[k] η).map (fun x => (x i : ℝ))) s)
            Filter.atTop (nhds (marginal s))

end WantedExt.Biology.Dynamics.BakSneppen
