/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SplittingTree
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Splitting trees with Poisson immigration

Immigrants arrive at the points of a Poisson process, given by i.i.d. interarrival times `T`,
and each founds an independent splitting tree `F i`. This module defines the quantities of
that model: survival of a tree (`Survives`), the Malthusian limit of a family (`famLimit`), the
index, immigration time and limit of the `i`-th surviving family (`survIdx`, `survBirth`,
`survLim`), the survival mark used for Poisson thinning (`survMark`) and the total population
(`immTotal`).

## References

* M. Richard, "Limit theorems for supercritical age-dependent branching processes with neutral
  immigration", Advances in Applied Probability 43(1) (2011), 276–300,
  https://doi.org/10.1239/aap/1300198523; arXiv:1007.5428, Section 2.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.SplittingTreeImmigration

open ProbabilityTheory Filter Topology
open Domains.Biology.PopulationGenetics.SplittingTree
open scoped ENNReal NNReal

/-- **Survival of a splitting tree.** Individuals are alive at every nonnegative time. -/
def Survives (ω : Sample) : Prop :=
  ∀ t : ℝ, 0 ≤ t → popSize ω t ≠ 0

/-- **Malthusian limit of an immigrant family.** The limit of `e^{-η t} N_t` as
`t → ∞` when it exists, and `0` otherwise. On surviving families it is the almost sure
limit `E` of the source. -/
noncomputable def famLimit {Ω : Type*} (F : ℕ → Ω → Sample) (η : ℝ) (j : ℕ)
    (ω : Ω) : ℝ :=
  haveI := Classical.propDecidable
    (∃ L : ℝ, Tendsto (fun t : ℝ => Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ))
      atTop (𝓝 L))
  if h : ∃ L : ℝ, Tendsto (fun t : ℝ => Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ))
      atTop (𝓝 L)
  then Classical.choose h else 0

/-- **Index of the `i`-th surviving family.** The least family index, then the least index
above the previous one, whose tree survives. It is `0` when fewer than `i + 1` families
survive (a null event under the hypotheses). -/
noncomputable def survIdx {Ω : Type*} (F : ℕ → Ω → Sample) : ℕ → Ω → ℕ
  | 0, ω =>
    haveI : DecidablePred (fun j => Survives (F j ω)) :=
      fun j => Classical.propDecidable (Survives (F j ω))
    haveI := Classical.propDecidable (∃ j, Survives (F j ω))
    if h : ∃ j, Survives (F j ω) then Nat.find h else 0
  | i + 1, ω =>
    haveI : DecidablePred (fun j => survIdx F i ω < j ∧ Survives (F j ω)) :=
      fun j => Classical.propDecidable (survIdx F i ω < j ∧ Survives (F j ω))
    haveI := Classical.propDecidable (∃ j, survIdx F i ω < j ∧ Survives (F j ω))
    if h : ∃ j, survIdx F i ω < j ∧ Survives (F j ω) then Nat.find h else 0

/-- **Immigration time of the `i`-th surviving family.** The time `T^{(i)}`: the arrival
time of its immigration, with families indexed from `0`. -/
noncomputable def survBirth {Ω : Type*} (T : ℕ → Ω → ℝ) (F : ℕ → Ω → Sample)
    (i : ℕ) (ω : Ω) : ℝ :=
  PoissonProcess.arrivalTime T (survIdx F i ω + 1) ω

/-- **Malthusian limit of the `i`-th surviving family.** The limit `E_i`. -/
noncomputable def survLim {Ω : Type*} (F : ℕ → Ω → Sample) (η : ℝ) (i : ℕ)
    (ω : Ω) : ℝ :=
  famLimit F η (survIdx F i ω) ω

/-- **Survival mark of a family.** The mark of each family, for Poisson thinning. -/
noncomputable def survMark {Ω : Type*} (F : ℕ → Ω → Sample) (j : ℕ) (ω : Ω) : Bool :=
  haveI := Classical.propDecidable (Survives (F j ω))
  decide (Survives (F j ω))

/-- **Total population with immigration.** The total number `I(t)` of individuals alive at
time `t` across the families that immigrated by time `t`: family `i` contributes its size
at age `t - S_{i+1}`, where `S_{i+1}` is its immigration time. -/
noncomputable def immTotal {Ω : Type*} (T : ℕ → Ω → ℝ) (F : ℕ → Ω → Sample)
    (t : ℝ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range (PoissonProcess.count T t.toNNReal ω),
    popSize (F i ω) (t - PoissonProcess.arrivalTime T (i + 1) ω)

end Domains.Biology.PopulationGenetics.SplittingTreeImmigration
