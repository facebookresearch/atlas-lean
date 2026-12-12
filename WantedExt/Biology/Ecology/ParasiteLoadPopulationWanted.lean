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
* `population_unique_in_law`: its mean quantity of parasites per expected cell and the law of the
  process `(Z_t)` (all finite-dimensional distributions) do not depend on the construction;
* `exists_unique_lineageLaw`: the typical cell `Y` exists and its law is unique;
* `many_to_one`: for every bounded measurable functional `F` of the paths up to time `t`,
  `E ∑_{u ∈ V_t} F(X^u_s, s ≤ t) = e^{(b-d) t} E F(Y_s, s ≤ t)`.

## Modelling choices

* The stochastic differential equations of the source are formalised through martingale problems
  (see the `Domains` module), so existence is of a population built from independent drivers by a
  flow of solutions (`IsFlow`) and uniqueness is uniqueness in law: the source's strong (pathwise)
  uniqueness is not expressed.
* The states `0` and `∞` of the load are included (`ℝ≥0∞`); a test function vanishes at `∞`.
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
`m` such that the population started from one cell with the load `x₀` is a population in the sense
of `IsPopulation`, with the mean quantity of parasites per expected cell `m`.

Source: Smadi (2023), Proposition 1.1. -/
theorem_wanted exists_population (M : Model) (hM : M.Assumptions) (x₀ : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (E : Type) (_ : MeasurableSpace E)
      (P : Measure Ω) (D : Drivers E Ω) (Φ : ℝ≥0∞ → ℝ≥0 → E → Path) (m : ℝ≥0 → ℝ)
      (ν : Measure E), IsPopulation M (x₀ : ℝ≥0∞) D Φ P m ν

/-- **Uniqueness in law of the population.** Under Assumption EU, two populations started from
the same load have the same mean quantity of parasites per expected cell, and the processes
`(Z_t)` of their loads have the same finite-dimensional distributions.

Source: Smadi (2023), Proposition 1.1 (uniqueness; the source's strong uniqueness is not
expressed). -/
theorem_wanted population_unique_in_law (M : Model) (hM : M.Assumptions) (x₀ : ℝ≥0)
    {Ω E Ω' E' : Type} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E}
    {mΩ' : MeasurableSpace Ω'} {mE' : MeasurableSpace E'} {P : Measure Ω} {P' : Measure Ω'}
    {D : Drivers E Ω} {D' : Drivers E' Ω'} {Φ : ℝ≥0∞ → ℝ≥0 → E → Path}
    {Φ' : ℝ≥0∞ → ℝ≥0 → E' → Path} {m m' : ℝ≥0 → ℝ} {ν : Measure E} {ν' : Measure E'}
    (h : IsPopulation M (x₀ : ℝ≥0∞) D Φ P m ν) (h' : IsPopulation M (x₀ : ℝ≥0∞) D' Φ' P' m' ν') :
    m = m' ∧ ∀ (n : ℕ) (ts : Fin n → ℝ≥0),
      AEMeasurable (fun ω i => Population.empirical M (x₀ : ℝ≥0∞) D Φ (ts i) ω) P ∧
      AEMeasurable (fun ω i => Population.empirical M (x₀ : ℝ≥0∞) D' Φ' (ts i) ω) P' ∧
      P.map (fun ω i => Population.empirical M (x₀ : ℝ≥0∞) D Φ (ts i) ω) =
        P'.map (fun ω i => Population.empirical M (x₀ : ℝ≥0∞) D' Φ' (ts i) ω)

/-- **The typical cell.** Under Assumption EU, for every initial load `x₀ ∈ [0, ∞)` there is a
unique law `𝕐` on paths such that, for some `m`, `IsLineageLaw M x₀ m 𝕐`: the process `Y` of
Eq. (1.5), with the lysis reinfection rate `r (E[Y_s])`, exists and has a unique law.

Source: Smadi (2023), Proposition 1.2 (uniqueness in law). -/
theorem_wanted exists_unique_lineageLaw (M : Model) (hM : M.Assumptions) (x₀ : ℝ≥0) :
    ∃! 𝕐 : Measure Path, ∃ m : ℝ≥0 → ℝ, IsLineageLaw M (x₀ : ℝ≥0∞) m 𝕐

/-- **Many-to-one formula.** Under Assumption EU, let the population start from one cell with the
load `x₀ ∈ [0, ∞)`, with the mean quantity of parasites per expected cell `m`, and let `𝕐` be the
law of the typical cell for the same `m`. Then for every `t ≥ 0` and every bounded measurable
functional `F` of the paths on `[0, t]`,
`E ∑_{u alive at t} F(X^u_s, s ≤ t) = e^{(b - d) t} E F(Y_s, s ≤ t)`, where `X^u_s` is the load at
time `s` of the ancestor of `u`.

Source: Smadi (2023), Proposition 1.2, Eq. (1.4). -/
theorem_wanted many_to_one (M : Model) (hM : M.Assumptions) (x₀ : ℝ≥0)
    {Ω E : Type} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {P : Measure Ω}
    {D : Drivers E Ω} {Φ : ℝ≥0∞ → ℝ≥0 → E → Path} {m : ℝ≥0 → ℝ} {ν : Measure E}
    (hpop : IsPopulation M (x₀ : ℝ≥0∞) D Φ P m ν) (𝕐 : Measure Path)
    (hY : IsLineageLaw M (x₀ : ℝ≥0∞) m 𝕐) (t : ℝ≥0) (F : (Icc (0 : ℝ≥0) t → ℝ≥0∞) → ℝ)
    (hF : Measurable F) (hFb : ∃ C : ℝ, ∀ y, |F y| ≤ C) :
    ∫ ω, ∑' a : Cell, open Classical in
        (if Population.alive M (x₀ : ℝ≥0∞) D Φ t a ω then
          F (fun s => Population.lineage M (x₀ : ℝ≥0∞) D Φ a ω s) else 0) ∂P =
      Real.exp (((M.b : ℝ) - M.d) * t) * ∫ y, F (fun s => y s) ∂𝕐

end WantedExt.Biology.Ecology.ParasiteLoadPopulationWanted
