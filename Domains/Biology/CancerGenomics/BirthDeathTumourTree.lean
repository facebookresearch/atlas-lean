/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card

/-!
# The cell tree of a birth–death tumour with Poisson mutations

A tumour starts at time `0` with `N₀` cells. Every cell lives an exponentially distributed time
with rate `b + d` and then divides with probability `b / (b + d)` or dies with probability
`d / (b + d)`, independently of everything else; so each cell divides at rate `b` and dies at
rate `d` (a linear birth–death process). At a division the cell is replaced by two daughter
cells, each of which receives an independent `Poisson(m)` number of new mutations, all distinct
from every other mutation (infinite sites). This file builds that process on one probability
space, as a deterministic function of independent noise attached to the vertices of an infinite
forest of potential cells, and defines the random quantities of Stein and Werner's site frequency
spectrum and mutational burden at a fixed time `t`.

## The construction

* A potential cell is a pair `(i, p) : Cell = ℕ × List Bool`: the founder `i` (born at time `0`
  when `i < N₀`) followed by the daughter choices `p` read from the most recent division
  backwards, so the daughters of `(i, p)` are `(i, false :: p)` and `(i, true :: p)`, and
  `(i, q)` descends from `(i, p)` exactly when `p` is a suffix of `q`.
* Each potential cell `c` carries noise `ω c = (U, V, K)` with `U, V` uniform on `[0, 1]` and
  `K ~ Poisson(m)`, independent over the coordinates and over all cells (`noiseLaw`). The cell
  lives `-ln U / (b + d)` (`lifetime`), divides at the end of its life when `V < b / (b + d)`
  (`Divides`) and otherwise dies, and `K` is the number of new mutations it received at its birth
  (`newMutations`; unused for founders).
* A cell is born when its mother is born and divides (`IsBorn`); it is born at the end of its
  mother's life (`birthTime`) and alive at time `t` when `birthTime ≤ t < birthTime + lifetime`
  (`IsAlive`).

## The random quantities at time `t`

* `popSize`: the number `Z(t)` of cells alive at time `t`; `Survives`: the event that some cell
  is alive at time `t`; `survivalLaw`: the noise law conditioned on that event.
* `familySize c`: the number of cells alive at time `t` that descend from `c` (`c` included), the
  number of cells carrying the mutations of `c`.
* `branchCount k` (`W_k`): the number of non-founder cells born by time `t` whose family at time
  `t` has exactly `k` cells; `sfsNewCount k` (`S_k^{(new)}`): the number of their new mutations.
* `nodeCount` (`R`): the number of non-founder cells born by time `t` with at least one living
  descendant at time `t`; `burdenNewCount` (`B^{(new)}`): the number of their new mutations.
* For a fixed configuration of mutations present at time `0`, mutation `j` carried by the
  founders `carriers j`, `cloneSize` is the number of cells alive at time `t` that carry it,
  `sfsPreCount k` (`S_k^{(pre)}`) and `burdenPreCount` (`B^{(pre)}`) count the mutations carried
  by exactly `k` and by at least one cell at time `t`, and `initialSFS k'` is the number carried
  by exactly `k'` founders.

## Conventions

The definitions are total. A uniform coordinate `U ∈ {0, 1}` gives lifetime `0` (with
`ln 0 = 0`), and the counts use `Set.ncard` and `finsum`, which are `0` on infinite sets; these
cases have probability `0` when `b + d > 0`. For `b + d = 0` the definitions do not describe a
birth–death process (the lifetime is `0 / 0 = 0`), and statements about the process assume
`0 < b + d`. A daughter born at time `s` is alive from time `s` on, so the population size is
right-continuous in time.

## References

* A. Stein and B. Werner, *On the patterns of genetic intra-tumor heterogeneity before and after
  treatment*, Genetics 230 (2025), iyaf101, <https://doi.org/10.1093/genetics/iyaf101>,
  PMCID PMC12341898: Theoretical framework, Eqs. (4) and (14), Materials and methods.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

namespace Domains.Biology.CancerGenomics.BirthDeathTumourTree

/-- A potential cell `(i, p)`: the founder `i` followed by the daughter choices `p`, listed from
the most recent division backwards. The founder is `(i, [])` and the daughters of `(i, p)` are
`(i, false :: p)` and `(i, true :: p)`. -/
abbrev Cell := ℕ × List Bool

/-- The noise of one potential cell: a uniform clock coordinate `U`, a uniform coordinate `V`
choosing between division and death, and the number `K` of new mutations the cell receives at
its birth. -/
abbrev CellNoise := I × I × ℕ

/-- The noise of the whole forest of potential cells. -/
abbrev Noise := Cell → CellNoise

/-- The law of one cell's noise: `U` and `V` uniform on `[0, 1]` and `K ~ Poisson(m)`, all
independent. -/
noncomputable def cellLaw (m : ℝ≥0) : Measure CellNoise :=
  (volume : Measure I).prod ((volume : Measure I).prod (poissonMeasure m))

instance (m : ℝ≥0) : IsProbabilityMeasure (cellLaw m) := by
  unfold cellLaw
  infer_instance

/-- The law of the noise: independent copies of `cellLaw m` at all potential cells. -/
noncomputable def noiseLaw (m : ℝ≥0) : Measure Noise :=
  Measure.infinitePi fun _ : Cell ↦ cellLaw m

instance (m : ℝ≥0) : IsProbabilityMeasure (noiseLaw m) := by
  unfold noiseLaw
  infer_instance

/-- The lifetime `-ln U / (b + d)` of the potential cell `c`, exponentially distributed with rate
`b + d` when `b + d > 0`, as `U` is uniform on `[0, 1]`. -/
noncomputable def lifetime (b d : ℝ) (ω : Noise) (c : Cell) : ℝ :=
  -Real.log ((ω c).1 : ℝ) / (b + d)

/-- The potential cell `c` divides at the end of its life (rather than dying) when its coordinate
`V` is below `b / (b + d)`, an event of probability `b / (b + d)` for `0 ≤ b`, `0 ≤ d`,
`0 < b + d`. -/
def Divides (b d : ℝ) (ω : Noise) (c : Cell) : Prop :=
  ((ω c).2.1 : ℝ) < b / (b + d)

/-- The number `K` of new mutations that the potential cell `c` receives at its birth, a
`Poisson(m)` count under `noiseLaw m`. It is used for daughter cells only: the mutations that
founders carry at time `0` are described separately. -/
def newMutations (ω : Noise) (c : Cell) : ℕ :=
  (ω c).2.2

/-- The potential cell `(i, p)` is born: a founder `(i, [])` is born (at time `0`) when
`i < N₀`, and a daughter `(i, x :: p)` when its mother `(i, p)` is born and divides. -/
def IsBorn (N₀ : ℕ) (b d : ℝ) (ω : Noise) (i : ℕ) : List Bool → Prop
  | [] => i < N₀
  | _ :: p => IsBorn N₀ b d ω i p ∧ Divides b d ω (i, p)

/-- The birth time of the potential cell `(i, p)`: `0` for a founder, and for a daughter the end
`birthTime (i, p) + lifetime (i, p)` of its mother's life. -/
noncomputable def birthTime (b d : ℝ) (ω : Noise) (i : ℕ) : List Bool → ℝ
  | [] => 0
  | _ :: p => birthTime b d ω i p + lifetime b d ω (i, p)

/-- The potential cell `c` is born by time `t`. -/
def BornBy (N₀ : ℕ) (b d : ℝ) (ω : Noise) (t : ℝ) (c : Cell) : Prop :=
  IsBorn N₀ b d ω c.1 c.2 ∧ birthTime b d ω c.1 c.2 ≤ t

/-- The potential cell `c` is alive at time `t`: it is born, and
`birthTime c ≤ t < birthTime c + lifetime c`. -/
def IsAlive (N₀ : ℕ) (b d : ℝ) (ω : Noise) (t : ℝ) (c : Cell) : Prop :=
  BornBy N₀ b d ω t c ∧ t < birthTime b d ω c.1 c.2 + lifetime b d ω c

/-- The cell `c'` is `c` or one of its descendants. -/
def IsDescendant (c c' : Cell) : Prop :=
  c'.1 = c.1 ∧ c.2 <:+ c'.2

/-- The population size `Z(t)`: the number of cells alive at time `t` (`0` if infinitely many,
an event of probability `0`). -/
noncomputable def popSize (N₀ : ℕ) (b d : ℝ) (t : ℝ) (ω : Noise) : ℕ :=
  {c | IsAlive N₀ b d ω t c}.ncard

/-- The survival event: some cell is alive at time `t`. -/
def Survives (N₀ : ℕ) (b d : ℝ) (t : ℝ) : Set Noise :=
  {ω | ∃ c, IsAlive N₀ b d ω t c}

/-- The noise law conditioned on survival to time `t`. When survival has probability `0` this is
the zero measure, as for every conditioning on a null event. -/
noncomputable def survivalLaw (m : ℝ≥0) (N₀ : ℕ) (b d : ℝ) (t : ℝ) : Measure Noise :=
  (noiseLaw m)[|Survives N₀ b d t]

/-- The family size of `c` at time `t`: the number of cells alive at time `t` that are `c` or
descend from it, which is the number of cells carrying each new mutation of `c` (`0` if
infinitely many). -/
noncomputable def familySize (N₀ : ℕ) (b d : ℝ) (t : ℝ) (ω : Noise) (c : Cell) : ℕ :=
  {c' | IsAlive N₀ b d ω t c' ∧ IsDescendant c c'}.ncard

/-- The non-founder cells born by time `t` whose new mutations are carried by exactly `k` cells
at time `t`: the branches of width `k` of the cell tree on `[0, t]`. -/
def branches (N₀ : ℕ) (b d : ℝ) (t : ℝ) (k : ℕ) (ω : Noise) : Set Cell :=
  {c | c.2 ≠ [] ∧ BornBy N₀ b d ω t c ∧ familySize N₀ b d t ω c = k}

/-- `W_k`: the number of branches of width `k`, that is, of non-founder cells born by time `t`
whose family at time `t` has exactly `k` cells (`0` if infinitely many). -/
noncomputable def branchCount (N₀ : ℕ) (b d : ℝ) (t : ℝ) (k : ℕ) (ω : Noise) : ℕ :=
  (branches N₀ b d t k ω).ncard

/-- `S_k^{(new)}`: the number of mutations that arose during `[0, t]` and are carried by exactly
`k` cells at time `t`, the total of the new mutations of the branches of width `k` (`0` if
infinitely many branches carry some). -/
noncomputable def sfsNewCount (N₀ : ℕ) (b d : ℝ) (t : ℝ) (k : ℕ) (ω : Noise) : ℕ :=
  ∑ᶠ c ∈ branches N₀ b d t k ω, newMutations ω c

/-- The non-founder cells born by time `t` with at least one living descendant (themselves
included) at time `t`: the nodes of the cell tree on `[0, t]` that carry new mutations still
present at time `t`. -/
def livingNodes (N₀ : ℕ) (b d : ℝ) (t : ℝ) (ω : Noise) : Set Cell :=
  {c | c.2 ≠ [] ∧ BornBy N₀ b d ω t c ∧ 1 ≤ familySize N₀ b d t ω c}

/-- `R`: the number of non-founder cells born by time `t` with at least one living descendant at
time `t` (`0` if infinitely many). -/
noncomputable def nodeCount (N₀ : ℕ) (b d : ℝ) (t : ℝ) (ω : Noise) : ℕ :=
  (livingNodes N₀ b d t ω).ncard

/-- `B^{(new)}`: the total mutational burden of mutations that arose during `[0, t]`, the number
of them carried by at least one cell at time `t` (`0` if infinitely many nodes carry some). -/
noncomputable def burdenNewCount (N₀ : ℕ) (b d : ℝ) (t : ℝ) (ω : Noise) : ℕ :=
  ∑ᶠ c ∈ livingNodes N₀ b d t ω, newMutations ω c

/-- The number of cells alive at time `t` that descend from one of the founders in `C`, the
number of cells carrying a mutation present at time `0` exactly in the founders `C` (`0` if
infinitely many). -/
noncomputable def cloneSize (N₀ : ℕ) (b d : ℝ) (t : ℝ) (C : Finset (Fin N₀)) (ω : Noise) : ℕ :=
  {c | IsAlive N₀ b d ω t c ∧ ∃ i ∈ C, (i : ℕ) = c.1}.ncard

/-- The initial site frequency spectrum `S_{k'}^{(init)}` of a configuration of mutations present
at time `0`, mutation `j` being carried exactly by the founders `carriers j`: the number of these
mutations carried by exactly `k'` founders. -/
def initialSFS {N₀ : ℕ} {ι : Type*} [Fintype ι] (carriers : ι → Finset (Fin N₀)) (k' : ℕ) : ℕ :=
  (Finset.univ.filter fun j ↦ (carriers j).card = k').card

/-- `S_k^{(pre)}`: the number of mutations of the initial configuration `carriers` that are
carried by exactly `k` cells at time `t`. -/
noncomputable def sfsPreCount {N₀ : ℕ} (b d : ℝ) (t : ℝ) {ι : Type*} [Fintype ι]
    (carriers : ι → Finset (Fin N₀)) (k : ℕ) (ω : Noise) : ℕ :=
  (Finset.univ.filter fun j ↦ cloneSize N₀ b d t (carriers j) ω = k).card

/-- `B^{(pre)}`: the number of mutations of the initial configuration `carriers` that are carried
by at least one cell at time `t`. -/
noncomputable def burdenPreCount {N₀ : ℕ} (b d : ℝ) (t : ℝ) {ι : Type*} [Fintype ι]
    (carriers : ι → Finset (Fin N₀)) (ω : Noise) : ℕ :=
  (Finset.univ.filter fun j ↦ 1 ≤ cloneSize N₀ b d t (carriers j) ω).card

/-- **Lifetimes are nonnegative.** For `b + d > 0`, every potential cell's lifetime
`-ln U / (b + d)` is nonnegative, as `ln U ≤ 0` for `U ∈ [0, 1]`. -/
theorem lifetime_nonneg {b d : ℝ} (hbd : 0 < b + d) (ω : Noise) (c : Cell) :
    0 ≤ lifetime b d ω c :=
  div_nonneg (neg_nonneg.2 (Real.log_nonpos (ω c).1.2.1 (ω c).1.2.2)) hbd.le

/-- **Birth times are nonnegative.** For `b + d > 0`, every potential cell's birth time, the sum
of its ancestors' lifetimes, is nonnegative. -/
theorem birthTime_nonneg {b d : ℝ} (hbd : 0 < b + d) (ω : Noise) (i : ℕ) (p : List Bool) :
    0 ≤ birthTime b d ω i p := by
  induction p with
  | nil => exact le_rfl
  | cons x p ih => exact add_nonneg ih (lifetime_nonneg hbd ω (i, p))

end Domains.Biology.CancerGenomics.BirthDeathTumourTree
