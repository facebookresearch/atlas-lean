/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure
public import Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum

/-!
# The birth–death tumour with neutral mutations

This file constructs the stochastic model of Gunnarsson, Leder and Foo from independent noise.
Cells are the vertices of the infinite binary (Ulam–Harris) tree: the root `[]` is the
tumour-initiating cell, and the two daughters of the cell `v` are `false :: v` and `true :: v`.
Each cell `v` has three independent coordinates of the noise `ω : Noise`:

* a uniform `ω.1 (v, 0)` giving its lifetime `-log (ω.1 (v, 0)) / (r₀ + d₀)`, exponential with rate
  `r₀ + d₀`;
* a uniform `ω.1 (v, 1)` deciding its fate at the end of its life: it divides into its two
  daughters if `ω.1 (v, 1) < r₀ / (r₀ + d₀)`, and dies otherwise;
* a count `ω.2 v ∈ ℕ` of the new neutral mutations it acquires at its birth (the root acquires
  none), with a law `μ` on `ℕ` of mean `w / 2`: each daughter strand acquires `w / 2` mutations on
  average, so each division adds `w` on average (the infinite-sites model: every mutation is new).

Under `noiseLaw μ` all coordinates are independent, the uniforms have Lebesgue law on `[0, 1]` and
the counts have law `μ`. A cell is born when all its ancestors divided, is born at the end of its
mother's life and lives on `[birth time, birth time + lifetime)`, so `population P ω t` is the size
`Z₀(t)` of a binary birth–death process started from one cell, with division rate `r₀` and death
rate `d₀`. A mutation acquired by the cell `v` is carried at time `t` by the living descendants of
`v` (`v` included); `siteFrequencySpectrum P ω t j` is the number `S_j(t)` of mutations carried by
exactly `j ≥ 1` cells, and `skeletonSiteFrequencySpectrum P ω t j` the number `S̃_j(t)` carried by
exactly `j` skeleton cells (cells whose clone never dies out). Counts of cells are in `ℕ∞` and
counts of mutations in `ℝ≥0∞`, so no value is truncated. The expectations of these spectra are
stated in `WantedExt.Biology.CancerGenomics.TumorSiteFrequencySpectrumWanted`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, "Exact site frequency spectra of neutrally evolving
tumors: a transition between power laws reveals a signature of cell viability", Theoretical
Population Biology 142 (2021), 67–90; arXiv:2102.11959v2, Sections 2.1–2.3, 3.2 (eqs. (10)–(11))
and 4.1 (eqs. (18)–(19)). <https://doi.org/10.48550/arXiv.2102.11959>
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal

namespace Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum

/-- The Ulam–Harris address of a potential cell: the root `[]` is the tumour-initiating cell, and
the two daughters of the cell `v` are `false :: v` and `true :: v`. The descendants of `v` (`v`
included) are the addresses having `v` as a suffix.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.1. -/
abbrev Cell := List Bool

/-- The noise driving the tumour: two unit-interval coordinates per cell, `(v, 0)` for its
lifetime and `(v, 1)` for its fate, and one natural number per cell, its count of new
mutations. -/
abbrev Noise := (Cell × Fin 2 → unitInterval) × (Cell → ℕ)

/-- The law of the noise for a mutation-count law `μ` on `ℕ`: the product of Lebesgue measure on
`[0, 1]` over all clock and fate coordinates and of `μ` over all mutation counts, every coordinate
independent. It is a probability measure when `μ` is one.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Sections 2.1 and 2.3. -/
noncomputable def noiseLaw (μ : Measure ℕ) : Measure Noise :=
  (Measure.infinitePi fun _ : Cell × Fin 2 ↦ (volume : Measure unitInterval)).prod
    (Measure.infinitePi fun _ : Cell ↦ μ)

instance isProbabilityMeasure_noiseLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (noiseLaw μ) := by
  unfold noiseLaw
  infer_instance

namespace BirthDeathParams

variable (P : BirthDeathParams)

/-- The lifetime `-log (ω.1 (v, 0)) / (r₀ + d₀)` of the cell `v`, exponential with rate
`r₀ + d₀` under `noiseLaw μ` (`Real.log 0 = 0` gives the lifetime `0` on the null event
`ω.1 (v, 0) = 0`).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.1. -/
noncomputable def lifetime (ω : Noise) (v : Cell) : ℝ :=
  -Real.log (ω.1 (v, 0) : ℝ) / (P.divisionRate + P.deathRate)

/-- The cell `v` divides into its two daughters at the end of its life (rather than dying) when
`ω.1 (v, 1) < r₀ / (r₀ + d₀)`, an event of probability `r₀ / (r₀ + d₀)` under `noiseLaw μ`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.1. -/
def Divides (ω : Noise) (v : Cell) : Prop :=
  (ω.1 (v, 1) : ℝ) < P.divisionRate / (P.divisionRate + P.deathRate)

/-- The cell `v` is born: the root is, and a daughter is born when its mother is born and
divides. -/
def IsBorn (ω : Noise) : Cell → Prop
  | [] => True
  | _ :: v => IsBorn ω v ∧ P.Divides ω v

/-- The birth time of the cell `v`: `0` for the root, and the end of its mother's life for a
daughter. -/
noncomputable def birthTime (ω : Noise) : Cell → ℝ
  | [] => 0
  | _ :: v => birthTime ω v + P.lifetime ω v

/-- The cell `v` is alive at time `t`: it is born and `birthTime ≤ t < birthTime + lifetime`. -/
def IsAlive (ω : Noise) (t : ℝ) (v : Cell) : Prop :=
  P.IsBorn ω v ∧ P.birthTime ω v ≤ t ∧ t < P.birthTime ω v + P.lifetime ω v

/-- The tumour size `Z₀(t)`: the number of cells alive at time `t`, in `ℕ∞`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.1. -/
noncomputable def population (ω : Noise) (t : ℝ) : ℕ∞ :=
  {v : Cell | P.IsAlive ω t v}.encard

/-- The cell `u` is a skeleton cell at time `t`: it is alive at `t` and its clone never dies out
(at every time `s ≥ t` some descendant of `u` is alive).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.2. -/
def IsSkeleton (ω : Noise) (t : ℝ) (u : Cell) : Prop :=
  P.IsAlive ω t u ∧ ∀ s, t ≤ s → ∃ x : Cell, u <:+ x ∧ P.IsAlive ω s x

/-- The number of cells alive at time `t` that descend from `v` (`v` included), in `ℕ∞`: the
number of cells carrying the mutations acquired by `v`. -/
noncomputable def cloneSize (ω : Noise) (t : ℝ) (v : Cell) : ℕ∞ :=
  {u : Cell | v <:+ u ∧ P.IsAlive ω t u}.encard

/-- The number of skeleton cells at time `t` that descend from `v` (`v` included), in `ℕ∞`. -/
noncomputable def skeletonCloneSize (ω : Noise) (t : ℝ) (v : Cell) : ℕ∞ :=
  {u : Cell | v <:+ u ∧ P.IsSkeleton ω t u}.encard

end BirthDeathParams

/-- The number of new mutations acquired by the cell `v` at its birth: `ω.2 v` for a daughter
cell, and `0` for the root (mutations present before the tumour starts are not counted).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.3. -/
def newMutations (ω : Noise) (v : Cell) : ℕ := if v = [] then 0 else ω.2 v

namespace BirthDeathParams

variable (P : BirthDeathParams)

/-- **The site frequency spectrum** `S_j(t)`: the number of mutations carried by exactly `j` cells
alive at time `t`, `∑_v (new mutations of v) · 1{cloneSize v = j}`, in `ℝ≥0∞`. The source takes
`j ≥ 1` (for `j = 0` the sum also counts the mutations of cells with no living descendant).

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.1. -/
noncomputable def siteFrequencySpectrum (ω : Noise) (t : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑' v : Cell, if P.cloneSize ω t v = j then (newMutations ω v : ℝ≥0∞) else 0

/-- **The skeleton site frequency spectrum** `S̃_j(t)`: the number of mutations carried by exactly
`j` skeleton cells at time `t`, `∑_v (new mutations of v) · 1{skeletonCloneSize v = j}`, in
`ℝ≥0∞`. The source takes `j ≥ 1`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 3.2. -/
noncomputable def skeletonSiteFrequencySpectrum (ω : Noise) (t : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑' v : Cell, if P.skeletonCloneSize ω t v = j then (newMutations ω v : ℝ≥0∞) else 0

/-- The non-extinction event `Ω∞ = {Z₀(t) > 0 for all t ≥ 0}`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 2.1. -/
def survivalEvent : Set Noise := {ω | ∀ t, 0 ≤ t → 0 < P.population ω t}

/-- The event `{Z₀(t) > 0}` that the tumour is alive at time `t`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.1. -/
def aliveAt (t : ℝ) : Set Noise := {ω | 0 < P.population ω t}

/-- The event `{τ_N < ∞}` that the tumour has exactly `N` cells at some time `t ≥ 0`.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.1, eq. (19). -/
def reachesSize (N : ℕ) : Set Noise := {ω | ∃ t, 0 ≤ t ∧ P.population ω t = N}

/-- The hitting time `τ_N = inf {t ≥ 0 | Z₀(t) = N}`, a real infimum: it is meant on the event
`reachesSize P N`, and is `0` (`sInf ∅`) off it.

Source: E. B. Gunnarsson, K. Leder and J. Foo, arXiv:2102.11959v2, Section 4.1, eq. (19). -/
noncomputable def hittingTime (ω : Noise) (N : ℕ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ P.population ω t = N}

end BirthDeathParams

end Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum
