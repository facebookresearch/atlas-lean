/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.ParasiteLoadPopulation

/-!
# Many-to-one formula for parasite loads in a dividing cell population with reinfection

Statements about the model of `Domains.Biology.Ecology.ParasiteLoadPopulation` under Assumption EU
(`Model.Assumptions`):

* `exists_population`: the population exists;
* `population_unique_in_law`: for a given mean quantity of parasites per expected cell `m`, the law
  of the process `(Z_t)` (all finite-dimensional distributions) does not depend on the
  construction;
* `exists_lineageProcess`, `lineageProcess_unique_in_law`: the typical cell `Y` exists and, for a
  given mean `m`, its law is unique;
* `many_to_one`: for every bounded measurable functional `F` of the paths up to time `t`,
  `E ∑_{u ∈ V_t} F(X^u_s, s ≤ t) = e^{(b-d) t} E F(Y_s, s ≤ t)`.

## Modelling choices

* The stochastic differential equations of the source are formalised through martingale problems
  (see the `Domains` module), so existence is of a population built from independent drivers by a
  flow of solutions (`IsFlow`) and uniqueness is uniqueness in law: the source's strong (pathwise)
  uniqueness is not expressed.
* The mean function `m` is a fixed point of the mean-field closure; its uniqueness is not
  claimed (with `r` only continuous it can fail, see the page-problem issue linked in the pull
  request), so the uniqueness statements are for a given `m`.
* The states `0` and `∞` of the load are included (`ℝ≥0∞`); a test function vanishes at `∞`. The
  mean quantity of parasites per expected cell is a value in `[0, ∞]` and the lysis reinfection
  rate is `r` extended by `r ∞ = sup r` (it can be infinite under Assumption EU).
* The population starts from one cell with the load `x₀ ∈ [0, ∞)`.
* The functional `F` of the many-to-one formula is a bounded function, measurable for the product
  σ-algebra, of the restriction of the path to `[0, t]`; the paths of `Y` and the lineages are
  almost surely càdlàg, so this is the source's class of bounded measurable functions on the
  Skorokhod space.

## References

* C. Smadi, *Parasite infection in a cell population with deaths and reinfections*, MathematicS in
  Action 12 (2023), 23–47, <https://doi.org/10.5802/msia.30>; preprint arXiv:2111.05084v1:
  Assumption EU, Propositions 1.1 and 1.2.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.ParasiteLoadPopulationWanted

open MeasureTheory Set
open scoped ENNReal NNReal
open Domains.Biology.Ecology.ParasiteLoadPopulation

/-- **Existence of the population.** Under Assumption EU, for every initial load `x₀ ∈ [0, ∞)`
there are a probability space, drivers of the cells, a flow of the load dynamics and a function
`m` with values in `[0, ∞]` such that the population started from one cell with the load `x₀` is a
population in the sense of `IsPopulation`, with the mean quantity of parasites per expected cell
`m`.

Source: Smadi (2023), Proposition 1.1 (existence; weak formulation, see the `Domains` module
doc). -/
theorem_wanted exists_population (M : Model) (hM : M.Assumptions) (x₀ : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (E : Type) (_ : MeasurableSpace E)
      (P : Measure Ω) (D : Drivers E Ω) (Φ : ℝ≥0∞ → ℝ≥0 → E → Path) (m : ℝ≥0 → ℝ≥0∞)
      (ν : Measure E), IsPopulation M (x₀ : ℝ≥0∞) D Φ P m ν

/-- **Uniqueness in law of the population for a given mean function.** Under Assumption EU, two
populations started from the same load and with the same mean quantity of parasites per expected
cell `m` have the same finite-dimensional distributions of the processes `(Z_t)` of their loads.

Source: derived here: for a given `m` the dynamics of a cell is a classical jump SDE with
time-dependent coefficients, whose martingale problem solutions are weak solutions (T. G. Kurtz,
*Equivalence of stochastic equations and martingale problems*, Stochastic Analysis 2010,
Springer, 2011) and are unique in law by the Yamada–Watanabe theorem for jump SDEs (M. Barczy,
Z. Li and G. Pap, ALEA 12 (2015), 129–161), applied to the problem stopped at the exit time of
`[0, n]` with `n → ∞`. -/
theorem_wanted population_unique_in_law (M : Model) (hM : M.Assumptions) (x₀ : ℝ≥0)
    {Ω E Ω' E' : Type} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E}
    {mΩ' : MeasurableSpace Ω'} {mE' : MeasurableSpace E'} {P : Measure Ω} {P' : Measure Ω'}
    {D : Drivers E Ω} {D' : Drivers E' Ω'} {Φ : ℝ≥0∞ → ℝ≥0 → E → Path}
    {Φ' : ℝ≥0∞ → ℝ≥0 → E' → Path} {m : ℝ≥0 → ℝ≥0∞} {ν : Measure E} {ν' : Measure E'}
    (h : IsPopulation M (x₀ : ℝ≥0∞) D Φ P m ν) (h' : IsPopulation M (x₀ : ℝ≥0∞) D' Φ' P' m ν') :
    ∀ (n : ℕ) (ts : Fin n → ℝ≥0),
      AEMeasurable (fun ω i => Population.empirical M (x₀ : ℝ≥0∞) D Φ (ts i) ω) P ∧
      AEMeasurable (fun ω i => Population.empirical M (x₀ : ℝ≥0∞) D' Φ' (ts i) ω) P' ∧
      P.map (fun ω i => Population.empirical M (x₀ : ℝ≥0∞) D Φ (ts i) ω) =
        P'.map (fun ω i => Population.empirical M (x₀ : ℝ≥0∞) D' Φ' (ts i) ω)

/-- **Existence of the typical cell.** Under Assumption EU, for every initial load
`x₀ ∈ [0, ∞)` there are a probability space, a process `Y` and a function `m` with values in
`[0, ∞]` such that `IsLineageProcess M x₀ m P Y`: the process `Y` of Eq. (1.5), with the lysis
reinfection rate `r (E[Y_s])`, exists.

Source: Smadi (2023), Proposition 1.2 (existence; weak formulation). -/
theorem_wanted exists_lineageProcess (M : Model) (hM : M.Assumptions) (x₀ : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ≥0∞) (m : ℝ≥0 → ℝ≥0∞),
      IsLineageProcess M (x₀ : ℝ≥0∞) m P Y

/-- **Uniqueness in law of the typical cell for a given mean function.** Under Assumption EU, two
typical cells started from the same load and with the same mean `m` have the same
finite-dimensional distributions.

Source: derived here, for the reasons of `population_unique_in_law`: for a given `m` the equation
of Eq. (1.5) is a classical jump SDE with time-dependent coefficients. -/
theorem_wanted lineageProcess_unique_in_law (M : Model) (hM : M.Assumptions) (x₀ : ℝ≥0)
    {Ω Ω' : Type} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} {Y : ℝ≥0 → Ω → ℝ≥0∞} {Y' : ℝ≥0 → Ω' → ℝ≥0∞} {m : ℝ≥0 → ℝ≥0∞}
    (h : IsLineageProcess M (x₀ : ℝ≥0∞) m P Y) (h' : IsLineageProcess M (x₀ : ℝ≥0∞) m P' Y') :
    ∀ (n : ℕ) (ts : Fin n → ℝ≥0), P.map (fun ω i => Y (ts i) ω) = P'.map (fun ω i => Y' (ts i) ω)

/-- **Many-to-one formula.** Under Assumption EU, let the population start from one cell with the
load `x₀ ∈ [0, ∞)`, with the mean quantity of parasites per expected cell `m`, and let `Y` be the
typical cell for the same `m`. Then for every `t ≥ 0` and every bounded measurable functional `F`
of the paths on `[0, t]`,
`E ∑_{u alive at t} F(X^u_s, s ≤ t) = e^{(b - d) t} E F(Y_s, s ≤ t)`, where `X^u_s` is the load at
time `s` of the ancestor of `u`.

Source: Smadi (2023), Proposition 1.2, Eq. (1.4). -/
theorem_wanted many_to_one (M : Model) (hM : M.Assumptions) (x₀ : ℝ≥0)
    {Ω E Ω' : Type} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    {D : Drivers E Ω} {Φ : ℝ≥0∞ → ℝ≥0 → E → Path} {m : ℝ≥0 → ℝ≥0∞} {ν : Measure E}
    (hpop : IsPopulation M (x₀ : ℝ≥0∞) D Φ P m ν) {Y : ℝ≥0 → Ω' → ℝ≥0∞}
    (hY : IsLineageProcess M (x₀ : ℝ≥0∞) m P' Y) (t : ℝ≥0)
    (F : (Icc (0 : ℝ≥0) t → ℝ≥0∞) → ℝ) (hF : Measurable F) (hFb : ∃ C : ℝ, ∀ y, |F y| ≤ C) :
    ∫ ω, ∑' a : Cell, open Classical in
        (if Population.alive M (x₀ : ℝ≥0∞) D Φ t a ω then
          F (fun s => Population.lineage M (x₀ : ℝ≥0∞) D Φ a ω s) else 0) ∂P =
      Real.exp (((M.b : ℝ) - M.d) * t) * ∫ ω, F (fun s => Y s ω) ∂P'

end WantedExt.Biology.Ecology.ParasiteLoadPopulationWanted
