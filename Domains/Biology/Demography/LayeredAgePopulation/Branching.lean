/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.LayeredAgePopulation.Eigenproblem
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Independence.Basic

/-! # The independent lifetime and marked-division representation -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

@[expose] public section

namespace Domains.Biology.Demography.LayeredAgePopulation

instance : MeasurableSpace DivisionOutcome := ⊤

/-- A living cell is described by its layer and nonnegative age.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1, stochastic model](https://arxiv.org/abs/1712.05372v1). -/
abbrev Cell (n : ℕ) := Fin (n + 1) × ℝ≥0

/-- Genealogical addresses from `m` initial cells. A daughter is formed by adding a bit
at the front of its mother's list (the newest choice is stored first).

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1 and §7.2](https://arxiv.org/abs/1712.05372v1).

The address representation by a root and a binary word is derived here. -/
abbrev Address (m : ℕ) := Fin m × List Bool

variable {n m : ℕ}

/-- The stay-or-advance layer of a daughter given the joint outcome. For the mixed outcome
we label the resident daughter `false`. The last layer is absorbing.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1, Figure 1](https://arxiv.org/abs/1712.05372v1). -/
def childLayer (j : Fin (n + 1)) (o : DivisionOutcome) (daughter : Bool) : Fin (n + 1) :=
  let next := if h : j.val + 1 < n + 1 then (⟨j.val + 1, h⟩ : Fin (n + 1)) else j
  match o with
  | .bothStay => j
  | .oneEach => if daughter then next else j
  | .bothAdvance => next

/-- Each initial cell starts with its specified age, and every descendant starts at age zero.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1 and (2)](https://arxiv.org/abs/1712.05372v1). -/
def initialAge (initial : Fin m → Cell n) (v : Address m) : ℝ :=
  if v.2 = [] then (initial v.1).2.val else 0

/-- The law of the independent latent draws along the genealogy. For each potential mother
layer the waiting time and outcome have the joint survival law in §2.1: survival from an
initial age `a` for another `t` units is `exp(-∫[a,a+t] b)`, with the outcome distributed
according to the mother layer's three probabilities. The draws at distinct addresses are
independent; the draws for alternative layers of the same address need not be independent.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1 and initial condition in §2.2](https://arxiv.org/abs/1712.05372v1).

This marked-lifetime representation of the model in (2) is derived here. -/
structure Draws (M : Parameters n) (initial : Fin m → Cell n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Potential waiting time and division outcome at an address and mother layer. -/
  draw : Address m → Ω → Fin (n + 1) → ℝ × DivisionOutcome
  /-- Draws are measurable in the underlying probability space. -/
  measurable_draw : ∀ v j, Measurable (fun ω => draw v ω j)
  /-- Independence of the latent vectors for different cells. -/
  independent : iIndepFun draw μ
  /-- All potential waiting times are positive almost surely. -/
  positive : ∀ᵐ ω ∂μ, ∀ v j, 0 < (draw v ω j).1
  /-- Joint survival and outcome probabilities for each potential mother layer. -/
  survival_law : ∀ v j t, 0 ≤ t → ∀ o,
    μ.real {ω | t < (draw v ω j).1 ∧ (draw v ω j).2 = o} =
      Real.exp (-∫ a in initialAge initial v..initialAge initial v + t, M.rate j a) *
        M.offspring j o

variable {M : Parameters n} {initial : Fin m → Cell n}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Q : Draws M initial μ)

/-- The layer at birth and the birth time of a cell, computed recursively from its mother.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1 and (2)](https://arxiv.org/abs/1712.05372v1).

The recursion is derived here from independent lifetimes and resetting the daughters' ages. -/
def atBirth (ω : Ω) (i : Fin m) : List Bool → Fin (n + 1) × ℝ
  | [] => ((initial i).1, 0)
  | d :: ds =>
    let p := atBirth ω i ds
    let mark := Q.draw (i, ds) ω p.1
    (childLayer p.1 mark.2 d, p.2 + mark.1)

/-- The observed layer and age of a tracked address at time `t`, or `none` if it is not alive.
The birth time is included in the lifetime interval; the division time is excluded.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1 and (1)–(2)](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def cellAt (t : ℝ) (ω : Ω) (v : Address m) : Option (Fin (n + 1) × ℝ) :=
  let p := atBirth Q ω v.1 v.2
  if p.2 ≤ t ∧ t < p.2 + (Q.draw v ω p.1).1 then
    some (p.1, initialAge initial v + (t - p.2))
  else none

/-- Nonexplosive realizations of the genealogy have only finitely many born addresses by
each finite time, almost surely.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.1 and moment estimate (32)](https://arxiv.org/abs/1712.05372v1). -/
def Nonexplosive : Prop :=
  ∀ᵐ ω ∂μ, ∀ t ≥ 0, {v : Address m | (atBirth Q ω v.1 v.2).2 ≤ t}.Finite

/-- The natural history of the observed, genealogically labelled population. It reveals
births and ages through the present time, not latent future marks.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, §2.2–2.4](https://arxiv.org/abs/1712.05372v1).

This observation filtration is the natural history for the marked-lifetime representation. -/
def IsHistory (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) : Prop :=
  ∀ t, F t = ⨆ s : Set.Iic t, MeasurableSpace.comap
    (fun ω v => (Equiv.optionEquivSumPUnit _ (cellAt Q (s.val : ℝ) ω v) :
      (Fin (n + 1) × ℝ) ⊕ PUnit.{1})) inferInstance

/-- Pair the living population with an age-dependent weight, summing over its cells.
Under nonexplosion this is a finite sum almost surely at every nonnegative time.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, (1) and Theorem 13](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def populationPair (φ : Fin (n + 1) → ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑' v : Address m, match cellAt Q t ω v with
    | some (j, a) => φ j a
    | none => 0

/-- The square-integrable-martingale candidate: multiply the reproductive-value pairing by
`exp(-λt)`.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, Theorem 13](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def martingaleWeight (growth : ℝ) (φ : Fin (n + 1) → ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := Real.exp (-growth * t.val) * populationPair Q φ t.val ω

/-- The mean number of living cells in layer `j` of age at most `a`.

Source: Clément, Robin and Yvinec, [arXiv:1712.05372v1, (6)](https://arxiv.org/abs/1712.05372v1). -/
noncomputable def meanCount (j : Fin (n + 1)) (a t : ℝ) : ℝ :=
  ∫ ω, populationPair Q (fun i s => if i = j ∧ s ≤ a then 1 else 0) t ω ∂μ

end Domains.Biology.Demography.LayeredAgePopulation
