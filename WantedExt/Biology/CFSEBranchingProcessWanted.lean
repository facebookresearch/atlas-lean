/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# A generation-structured branching process for CFSE cell proliferation data

Hyrien, Chen and Zand's age-dependent branching process for a cell population followed through
successive generations, as in CFSE-labeling (dye-dilution) experiments.

## The model

The population starts from `N₀` live cells of generation `1`. A live cell of generation `g` (one
that has divided `g - 1` times) completes its lifespan and then either divides into two live cells
of generation `g + 1`, with probability `p g`, or dies, becoming a dead cell of generation `g`. Its
time to division has law `F g` and its time to death has law `G g`: the lifespan is the time to
division when the cell divides and the time to death when it dies, so it has the mixture law
`p g • F g + (1 - p g) • G g` (`map_lifespan`). A dead cell of generation `g` disintegrates after a
further time with law `H g`. Cells evolve independently. The source calls the case `F g = G g` a
multitype Bellman–Harris process.

The file builds this process on one probability space (`noiseLaw`), as a deterministic function of
independent randomness attached to the vertices of a forest of potential cells.

* A potential cell is a pair `(i, w) : Cell = ℕ × List Bool`: the initiator cell `i` followed by
  the daughter choices `w`, listed from the most recent division backwards. Its daughters are
  `(i, false :: w)` and `(i, true :: w)`, its generation is `w.length + 1`, and its ancestors are
  the cells `(i, w.drop k)` for `1 ≤ k ≤ w.length`.
* Each potential cell `c` carries randomness `ω c = (ξ, τ¹, τ⁰, τᵈ)`: its fate `ξ` (`true` when
  it divides), its time to division `τ¹`, its time to death `τ⁰`, and the time `τᵈ` the dead cell
  it becomes, if it dies, takes to disintegrate. Under `noiseLaw P` these are independent, with laws
  `Ber(p g)`, `F g`, `G g` and `H g` for a cell of generation `g`, and independent over all cells.
  This is the source's representation of the lifespan as `τ¹` or `τ⁰` according to the fate.
* A cell is born when its mother is born and divides (`IsBorn`), at the end of its mother's life
  (`birthTime`). It is a live cell at time `t` when `birthTime ≤ t < birthTime + lifespan`
  (`IsLiveAt`); if it dies, its dead cell is present at time `t` when
  `birthTime + τ⁰ ≤ t < birthTime + τ⁰ + τᵈ` (`IsDeadAt`).
* `generationCount N₀ g s t` is `Z_{g,s}(t)`, the number of cells of generation `g` and status `s`
  present at time `t`: live cells for `s = true` and dead cells for `s = false`. Its expectation
  `m_{g,s}(t)` when the population starts from one initiator cell is `expectedCount P g s t`.

## Main statements

* `expectedCount_eq`: equations (1) and (2) of the source. With
  `𝓕_k = F 1 ∗ ⋯ ∗ F k` (`divisionTimeConv`, and `𝓕_0` the point mass at `0`), and a measure
  standing for its distribution function,
  `m_{g,1}(t) = 2^(g-1) p_1 ⋯ p_(g-1) [𝓕_(g-1)(t) - (𝓕_(g-1) ∗ (p_g F_g + (1 - p_g) G_g))(t)]` and
  `m_{g,0}(t) = 2^(g-1) p_1 ⋯ p_(g-1) (1 - p_g) [(𝓕_(g-1) ∗ G_g)(t) - (𝓕_(g-1) ∗ G_g ∗ H_g)(t)]`.
* `integral_generationCount_of_map_lineNoise`: dependence between cells that are not in direct line
  of descent (sisters, cousins, aunts) does not change the expected generation sizes. If another
  law of the randomness agrees with `noiseLaw P` along every line of descent, the expected counts
  are the same.
* `integral_generationCount_of_conditional_laws`: the source's Proposition 1. The expressions keep
  their form under any dependence between cells, with `p l` read as the conditional probability
  that a cell of generation `l` divides given that it is born, and the convolutions replaced by the
  conditional distribution functions `F̃`, `G̃`, `H̃` (`Ft`, `Gt`, `Ht` in Lean) of the sums of
  times along a line of descent, given the fates of its cells. The statement assumes, as the
  source's notation does, that these quantities are the same on every line of descent of the
  generation, and that the times of the cell itself are nonnegative.
* `competingRisk_exponential`: the competing-risk special case. If the fate and lifespan are
  decided by independent latent times `λ₀ ~ Exp(θ₀)` and `λ₁ ~ Exp(θ₁)`, the smaller one
  deciding both, then `p = θ₁ / (θ₀ + θ₁)` and the times to division and to death have the same
  distribution function, `1 - e^{-(θ₀ + θ₁) t}` for `t ≥ 0`.

## Conventions

The laws `F g`, `G g` and `H g` are probability measures on `ℝ` that give no mass to negative
times, as for the source's distribution functions of durations. The generation-indexed parameters
are used for `g ≥ 1` only. The counts use `Set.ncard`; for one initiator the cells of a given
generation are finitely many. A daughter born at time `s` is alive from time `s` on.

## References

* O. Hyrien, R. Chen and M. S. Zand, *An age-dependent branching process model for the analysis
  of CFSE-labeling experiments*, Biology Direct 5 (2010), 41,
  <https://doi.org/10.1186/1745-6150-5-41>: the model description, equations (1), (2), (5) and
  (6) with the exponential example after them, and Proposition 1 with its derivation in "Effects
  of cellular dependencies".
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace WantedExt.Biology.CFSEBranchingProcessWanted

/-- The parameters of the model, indexed by the generation `g ≥ 1` (the values at `0` are not
used): the probability `p g` that a live cell of generation `g` divides, and the laws `F g` of its
time to division, `G g` of its time to death and `H g` of the time a dead cell of generation `g`
takes to disintegrate. The laws are probability measures on `ℝ` that give no mass to negative
times. -/
structure Parameters where
  /-- The probability `p g` that a live cell of generation `g` divides. -/
  p : ℕ → I
  /-- The law `F g` of the time to division of a live cell of generation `g`. -/
  F : ℕ → Measure ℝ
  /-- The law `G g` of the time to death of a live cell of generation `g`. -/
  G : ℕ → Measure ℝ
  /-- The law `H g` of the time to disintegration of a dead cell of generation `g`. -/
  H : ℕ → Measure ℝ
  /-- Each `F g` is a probability measure. -/
  isProbabilityMeasure_F : ∀ g, IsProbabilityMeasure (F g)
  /-- Each `G g` is a probability measure. -/
  isProbabilityMeasure_G : ∀ g, IsProbabilityMeasure (G g)
  /-- Each `H g` is a probability measure. -/
  isProbabilityMeasure_H : ∀ g, IsProbabilityMeasure (H g)
  /-- Times to division are nonnegative. -/
  F_Iio_zero : ∀ g, F g (Set.Iio 0) = 0
  /-- Times to death are nonnegative. -/
  G_Iio_zero : ∀ g, G g (Set.Iio 0) = 0
  /-- Times to disintegration are nonnegative. -/
  H_Iio_zero : ∀ g, H g (Set.Iio 0) = 0

attribute [instance] Parameters.isProbabilityMeasure_F Parameters.isProbabilityMeasure_G
  Parameters.isProbabilityMeasure_H

/-- A potential cell `(i, w)`: the initiator cell `i` followed by the daughter choices `w`, listed
from the most recent division backwards. The initiator is `(i, [])`, the daughters of `(i, w)` are
`(i, false :: w)` and `(i, true :: w)`, and the ancestors of `(i, w)` are the cells `(i, w.drop k)`
for `1 ≤ k ≤ w.length`. -/
abbrev Cell := ℕ × List Bool

/-- The randomness of one potential cell: its fate (`true` when it divides at the end of its life,
`false` when it dies), its time to division, its time to death, and the time to disintegration of
the dead cell it becomes if it dies. -/
abbrev CellNoise := Bool × ℝ × ℝ × ℝ

/-- The randomness of the whole forest of potential cells. -/
abbrev Noise := Cell → CellNoise

/-- The generation `w.length + 1` of the potential cell `(i, w)`: one more than the number of
divisions that lead to it from its initiator. -/
def generation (c : Cell) : ℕ :=
  c.2.length + 1

/-- The law of the randomness of a potential cell of generation `g`: the fate divides with
probability `p g`, and the fate, the time to division (law `F g`), the time to death (law `G g`)
and the time to disintegration (law `H g`) are independent. -/
noncomputable def cellLaw (P : Parameters) (g : ℕ) : Measure CellNoise :=
  (bernoulliMeasure true false (P.p g)).prod ((P.F g).prod ((P.G g).prod (P.H g)))

/-- The law of the process: independent copies of `cellLaw P (generation c)` at all potential
cells `c`, so that cells evolve independently. -/
noncomputable def noiseLaw (P : Parameters) : Measure Noise :=
  Measure.infinitePi fun c : Cell ↦ cellLaw P (generation c)

instance (P : Parameters) (g : ℕ) : IsProbabilityMeasure (cellLaw P g) := by
  unfold cellLaw
  infer_instance

instance (P : Parameters) : IsProbabilityMeasure (noiseLaw P) := by
  unfold noiseLaw
  infer_instance

/-- The fate of the potential cell `c`: `true` when it divides at the end of its life and `false`
when it dies. -/
def divides (ω : Noise) (c : Cell) : Bool :=
  (ω c).1

/-- The time to division of the potential cell `c`. -/
def divisionTime (ω : Noise) (c : Cell) : ℝ :=
  (ω c).2.1

/-- The time to death of the potential cell `c`. -/
def deathTime (ω : Noise) (c : Cell) : ℝ :=
  (ω c).2.2.1

/-- The time the dead cell of `c`, if `c` dies, takes to disintegrate. -/
def disintegrationTime (ω : Noise) (c : Cell) : ℝ :=
  (ω c).2.2.2

/-- The lifespan of the potential cell `c`: its time to division if it divides, and its time to
death if it dies. -/
def lifespan (ω : Noise) (c : Cell) : ℝ :=
  if divides ω c then divisionTime ω c else deathTime ω c

/-- The potential cell `(i, w)` is born: an initiator `(i, [])` is born (at time `0`) when
`i < N₀`, and a daughter `(i, x :: w)` when its mother `(i, w)` is born and divides. -/
def IsBorn (N₀ : ℕ) (ω : Noise) (i : ℕ) : List Bool → Prop
  | [] => i < N₀
  | _ :: w => IsBorn N₀ ω i w ∧ divides ω (i, w) = true

/-- The birth time of the potential cell `(i, w)`: `0` for an initiator, and for a daughter the end
`birthTime (i, w) + lifespan (i, w)` of its mother's life. -/
def birthTime (ω : Noise) (i : ℕ) : List Bool → ℝ
  | [] => 0
  | _ :: w => birthTime ω i w + lifespan ω (i, w)

/-- The potential cell `c` is a live cell at time `t`: it is born, and
`birthTime c ≤ t < birthTime c + lifespan c`. -/
def IsLiveAt (N₀ : ℕ) (ω : Noise) (t : ℝ) (c : Cell) : Prop :=
  IsBorn N₀ ω c.1 c.2 ∧ birthTime ω c.1 c.2 ≤ t ∧ t < birthTime ω c.1 c.2 + lifespan ω c

/-- The dead cell of the potential cell `c` is present at time `t`: `c` is born and dies at the end
of its life, at time `birthTime c + deathTime c ≤ t`, and its dead cell has not yet
disintegrated, `t < birthTime c + deathTime c + disintegrationTime c`. -/
def IsDeadAt (N₀ : ℕ) (ω : Noise) (t : ℝ) (c : Cell) : Prop :=
  IsBorn N₀ ω c.1 c.2 ∧ divides ω c = false ∧ birthTime ω c.1 c.2 + deathTime ω c ≤ t ∧
    t < birthTime ω c.1 c.2 + deathTime ω c + disintegrationTime ω c

/-- `Z_{g,s}(t)`: the number of cells of generation `g` and status `s` present at time `t` in the
population started by `N₀` initiator cells, counting live cells for `s = true` and dead cells for
`s = false` (`0` if there are infinitely many). -/
noncomputable def generationCount (N₀ g : ℕ) (s : Bool) (t : ℝ) (ω : Noise) : ℕ :=
  {c : Cell | generation c = g ∧ if s then IsLiveAt N₀ ω t c else IsDeadAt N₀ ω t c}.ncard

/-- `m_{g,s}(t)`: the expected number of cells of generation `g` and status `s` at time `t` when
the population starts from one initiator cell. -/
noncomputable def expectedCount (P : Parameters) (g : ℕ) (s : Bool) (t : ℝ) : ℝ :=
  ∫ ω, (generationCount 1 g s t ω : ℝ) ∂noiseLaw P

/-- `𝓕_k = F 1 ∗ ⋯ ∗ F k`, the convolution of the laws of the times to division of the first `k`
generations, which is the law of the sum of independent such times; `𝓕_0` is the point mass at
`0`, whose distribution function is the unit step at `0`. -/
noncomputable def divisionTimeConv (P : Parameters) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | k + 1 => divisionTimeConv P k ∗ P.F (k + 1)

/-- The mixture `p g • F g + (1 - p g) • G g`, the law of the lifespan of a live cell of
generation `g`. -/
noncomputable def lifespanLaw (P : Parameters) (g : ℕ) : Measure ℝ :=
  ENNReal.ofReal (P.p g) • P.F g + ENNReal.ofReal (1 - P.p g) • P.G g

/-- The lifespan of a potential cell `c` has the mixture law
`p g • F g + (1 - p g) • G g`, where `g` is the generation of `c`. -/
theorem_wanted map_lifespan (P : Parameters) (c : Cell) :
    (noiseLaw P).map (fun ω ↦ lifespan ω c) = lifespanLaw P (generation c)

/-- **Expected generation sizes** (Hyrien, Chen and Zand, equations (1) and (2)). For a
generation `g ≥ 1` and a time `t`, with one initiator cell and writing a measure for its
distribution function,
`m_{g,1}(t) = 2^(g-1) p_1 ⋯ p_(g-1) [𝓕_(g-1)(t) - (𝓕_(g-1) ∗ (p_g F_g + (1 - p_g) G_g))(t)]` and
`m_{g,0}(t) = 2^(g-1) p_1 ⋯ p_(g-1) (1 - p_g) [(𝓕_(g-1) ∗ G_g)(t) - (𝓕_(g-1) ∗ G_g ∗ H_g)(t)]`,
where `𝓕_k = F 1 ∗ ⋯ ∗ F k`. -/
theorem_wanted expectedCount_eq (P : Parameters) {g : ℕ} (hg : 1 ≤ g) (t : ℝ) :
    expectedCount P g true t =
        2 ^ (g - 1) * (∏ i ∈ Finset.Ico 1 g, (P.p i : ℝ)) *
          (cdf (divisionTimeConv P (g - 1)) t -
            cdf (divisionTimeConv P (g - 1) ∗ lifespanLaw P g) t) ∧
      expectedCount P g false t =
        2 ^ (g - 1) * (∏ i ∈ Finset.Ico 1 g, (P.p i : ℝ)) * (1 - P.p g) *
          (cdf (divisionTimeConv P (g - 1) ∗ P.G g) t -
            cdf (divisionTimeConv P (g - 1) ∗ P.G g ∗ P.H g) t)

/-- The randomness along the line of descent of the potential cell `(0, w)` of the population
started by the initiator `0`: the randomness `ω (0, w.drop k)` of `(0, w)` (at `k = 0`) and of its
ancestors. -/
def lineNoise (w : List Bool) (ω : Noise) : Fin (w.length + 1) → CellNoise :=
  fun k ↦ ω (0, w.drop k)

/-- **Dependence between cells that are not in direct line of descent does not change the
expected generation sizes** (Hyrien, Chen and Zand, after Proposition 1). If a law `Q` of the
randomness gives the randomness along every line of descent the same joint law as the model
`noiseLaw P`, whatever the dependence between cells that are not in direct line of descent (such
as sisters, cousins and aunts, in their fates or their lifespans), then the expected number of
cells of each generation and status at each time, for one initiator cell, is the model's
`expectedCount P g s t`. -/
theorem_wanted integral_generationCount_of_map_lineNoise (P : Parameters) (Q : Measure Noise)
    (hQ : ∀ w : List Bool, Q.map (lineNoise w) = (noiseLaw P).map (lineNoise w))
    (g : ℕ) (s : Bool) (t : ℝ) :
    ∫ ω, (generationCount 1 g s t ω : ℝ) ∂Q = expectedCount P g s t

/-- The sum `∑_{k=1}^{w.length} divisionTime (0, w.drop k)` of the times to division of the
ancestors of the potential cell `(0, w)`, which is its birth time when it is born. -/
noncomputable def ancestralDivisionTime (w : List Bool) (ω : Noise) : ℝ :=
  ∑ k ∈ Finset.Icc 1 w.length, divisionTime ω (0, w.drop k)

/-- **Proposition 1 of Hyrien, Chen and Zand: expected generation sizes without independence.**
Let `Q` be any probability law of the randomness and `g ≥ 1` a generation; cells may depend on
each other in any way. For a potential cell `(0, w)` of generation `g`, write `B_w` for the event
`IsBorn 1 · 0 w` that its ancestors all divided. Suppose that, on every line of descent to a
potential cell `(0, w)` of generation `g`:

* each cell `(0, w.drop k)` on the line divides with conditional probability `p l` given that it
  is born, where `l` is its generation (`hfate`);
* the times of `(0, w)` are nonnegative (`hnonneg`);
* the conditional distribution functions of the sums of times along the line, which are the
  source's `F̃`, `G̃` and `H̃`, do not depend on `w`: `Ft (g - 1)` for the ancestors' times to
  division given `B_w`; `Ft g` for these and the time to division of `(0, w)` given that `B_w`
  holds and `(0, w)` divides; and `Gt`, respectively `Ht`, for the ancestors' times to division and
  the time to death of `(0, w)`, respectively these and the time to disintegration of its dead
  cell, given that `B_w` holds and `(0, w)` dies (`hFt`, `hGt`, `hHt`).

Then, for one initiator cell,
`E Z_{g,1}(t) = 2^(g-1) p_1 ⋯ p_(g-1) (Ft (g-1) t - p_g Ft g t - (1 - p_g) Gt t)` and
`E Z_{g,0}(t) = 2^(g-1) p_1 ⋯ p_(g-1) (1 - p_g) (Gt t - Ht t)`. -/
theorem_wanted integral_generationCount_of_conditional_laws (p : ℕ → I) (Q : Measure Noise)
    [IsProbabilityMeasure Q] {g : ℕ} (hg : 1 ≤ g) (Ft : ℕ → ℝ → ℝ) (Gt Ht : ℝ → ℝ)
    (hfate : ∀ w : List Bool, w.length + 1 = g → ∀ k : Fin (w.length + 1),
      Q[|{ω | IsBorn 1 ω 0 (w.drop k)}].real {ω | divides ω (0, w.drop k) = true} =
        p (generation (0, w.drop k)))
    (hnonneg : ∀ w : List Bool, w.length + 1 = g → ∀ᵐ ω ∂Q,
      0 ≤ divisionTime ω (0, w) ∧ 0 ≤ deathTime ω (0, w) ∧ 0 ≤ disintegrationTime ω (0, w))
    (hFt : ∀ w : List Bool, w.length + 1 = g → ∀ x : ℝ,
      Q[|{ω | IsBorn 1 ω 0 w}].real {ω | ancestralDivisionTime w ω ≤ x} = Ft (g - 1) x ∧
        Q[|{ω | IsBorn 1 ω 0 w ∧ divides ω (0, w) = true}].real
          {ω | ancestralDivisionTime w ω + divisionTime ω (0, w) ≤ x} = Ft g x)
    (hGt : ∀ w : List Bool, w.length + 1 = g → ∀ x : ℝ,
      Q[|{ω | IsBorn 1 ω 0 w ∧ divides ω (0, w) = false}].real
        {ω | ancestralDivisionTime w ω + deathTime ω (0, w) ≤ x} = Gt x)
    (hHt : ∀ w : List Bool, w.length + 1 = g → ∀ x : ℝ,
      Q[|{ω | IsBorn 1 ω 0 w ∧ divides ω (0, w) = false}].real
        {ω | ancestralDivisionTime w ω + deathTime ω (0, w) +
          disintegrationTime ω (0, w) ≤ x} = Ht x)
    (t : ℝ) :
    ∫ ω, (generationCount 1 g true t ω : ℝ) ∂Q =
        2 ^ (g - 1) * (∏ i ∈ Finset.Ico 1 g, (p i : ℝ)) *
          (Ft (g - 1) t - p g * Ft g t - (1 - p g) * Gt t) ∧
      ∫ ω, (generationCount 1 g false t ω : ℝ) ∂Q =
        2 ^ (g - 1) * (∏ i ∈ Finset.Ico 1 g, (p i : ℝ)) * (1 - p g) * (Gt t - Ht t)

/-- **The competing-risk special case with exponential latent times** (Hyrien, Chen and Zand,
equations (5) and (6) and the example after them). Let the latent times `(λ₀, λ₁)` have
independent exponential laws with rates `θ₀ > 0` and `θ₁ > 0`. The cell divides when
`λ₁ ≤ λ₀` and dies when `λ₀ ≤ λ₁`, and its lifespan is `min λ₀ λ₁`. Then the probability of
division is `p = P(λ₁ ≤ λ₀) = θ₁ / (θ₀ + θ₁)`, and the distribution functions
`F(t) = P(λ₁ ≤ t | λ₁ ≤ λ₀)` of the time to division and `G(t) = P(λ₀ ≤ t | λ₀ ≤ λ₁)` of the time
to death are equal, with `F(t) = G(t) = 1 - e^{-(θ₀ + θ₁) t}` for `t ≥ 0`: in this case the times
to division and to death cannot differ in distribution. -/
theorem_wanted competingRisk_exponential {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁) :
    ((expMeasure θ₀).prod (expMeasure θ₁)).real {x | x.2 ≤ x.1} = θ₁ / (θ₀ + θ₁) ∧
      ∀ t : ℝ,
        ((expMeasure θ₀).prod (expMeasure θ₁))[|{x | x.2 ≤ x.1}].real {x | x.2 ≤ t} =
          ((expMeasure θ₀).prod (expMeasure θ₁))[|{x | x.1 ≤ x.2}].real {x | x.1 ≤ t} ∧
        (0 ≤ t →
          ((expMeasure θ₀).prod (expMeasure θ₁))[|{x | x.2 ≤ x.1}].real {x | x.2 ≤ t} =
            1 - Real.exp (-((θ₀ + θ₁) * t)))

end WantedExt.Biology.CFSEBranchingProcessWanted
