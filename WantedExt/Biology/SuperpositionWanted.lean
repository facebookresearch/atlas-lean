/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.Superspreading
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Data.Set.Card

@[expose] public section

namespace WantedExt.Biology.SuperpositionWanted

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.Epidemiology.Superspreading
open MathlibExt.Probability.GaltonWatson
open scoped BigOperators

/-- At each potential vertex, an offspring count and a sequence of edge delays.
The root is `[]`; `j :: v` is child `j` of vertex `v`, with children numbered from zero. -/
abbrev Transmission := List ℕ → ℕ × (ℕ → ℝ)

/-- Independent vertex marks, each consisting of a negative-binomial offspring count
and independent generation intervals with common law `G`, independent of the count.
For `R ≥ 0`, `k > 0` and a probability law `G`, this is a probability measure. -/
noncomputable def transmissionLaw (R k : ℝ) (G : Measure ℝ) : Measure Transmission :=
  Measure.infinitePi fun _ : List ℕ =>
    (nbOffspring R k).prod (Measure.infinitePi fun _ : ℕ => G)

/-- Infection time relative to the founder, or `none` for a vertex outside the genealogy.
Each existing case transmits to exactly its prescribed children, without susceptible depletion. -/
noncomputable def infectionTime (ξ : Transmission) : List ℕ → Option ℝ
  | [] => some 0
  | j :: v => (infectionTime ξ v).bind fun b =>
      if j < (ξ v).1 then some (b + (ξ v).2 j) else none

/-- Vertices infected by time `t`, including the founder when `t ≥ 0`. -/
def casesBy (ξ : Transmission) (t : ℝ) : Set (List ℕ) :=
  {v | ∃ b, infectionTime ξ v = some b ∧ b ≤ t}

/-- Single-founder cumulative cases, extended by zero before time zero.
`ncard` is zero for an infinite set; finite-time finiteness is part of the wanted conclusion. -/
noncomputable def cumulative (ξ : Transmission) (t : ℝ) : ℕ :=
  if t < 0 then 0 else (casesBy ξ t).ncard

/-- Vertices of the whole forest infected by calendar time `t`. -/
def forestCasesBy (n : ℕ) (ξ : Fin n → Transmission) (T : Fin n → ℝ) (t : ℝ) :
    Set (Fin n × List ℕ) :=
  {p | ∃ b, infectionTime (ξ p.1) p.2 = some b ∧ T p.1 + b ≤ t}

/-- Combined cumulative incidence counted directly in the forest.
As for `cumulative`, the infinite-set value is zero. -/
noncomputable def forestCumulative (n : ℕ) (ξ : Fin n → Transmission)
    (T : Fin n → ℝ) (t : ℝ) : ℕ :=
  (forestCasesBy n ξ T t).ncard

/-- Genealogical extinction: the forest has finitely many cases in total.
This includes every founder and ignores calendar introduction times. -/
def forestExtinct (n : ℕ) (ξ : Fin n → Transmission) : Prop :=
  {p : Fin n × List ℕ | ∃ b, infectionTime (ξ p.1) p.2 = some b}.Finite

/-- **Superposition of single-index-case branching epidemics.** With no susceptible depletion,
each case has independent negative-binomial offspring with mean `R ≥ 0` and dispersion `k > 0`,
and independent generation intervals with any probability law concentrated on `(0, ∞)`.
The raw forest law `hξ` specifies these independent marks before any epidemic counts are formed.
Introduction dates may be dependent among themselves; `hTξ` makes their entire vector independent
of transmission.

The single-founder process includes its index case at zero and is zero at negative times.
Finite-time counts are almost surely finite, explicitly preventing the infinite-set convention
of `ncard` from affecting incidence. The whole subtree processes are independent copies of this
process and independent of the introduction dates. Jointly with those dates, the combined process
has the law of their time-shifted sum. The founders' total direct offspring has negative-binomial
mean `n * R` and dispersion `n * k`; for `n = 0` its law is `dirac 0`. Genealogical extinction has
probability `q ^ n`, where `q` is the least fixed point of `nbPgf R k` in `[0, 1]`.

The offspring and extinction prerequisites are `nbOffspring`, `pgf_nbOffspring`,
`ProbabilityTheory.sum_negBinomialPMF_mul`, and `isLeast_extinctionProb_nbOffspring`.

Source: J. Riou and C. L. Althaus, "Pattern of early human-to-human transmission of Wuhan 2019
novel coronavirus (2019-nCoV), December 2019 to January 2020", Eurosurveillance 25(4) (2020),
2000058, section "Simulating early outbreak trajectories",
https://doi.org/10.2807/1560-7917.ES.2020.25.4.2000058. -/
theorem_wanted branching_epidemic_superposition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R k : ℝ) (hR : 0 ≤ R) (hk : 0 < k)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hG : ∀ᵐ d ∂G, 0 < d)
    (n : ℕ) (ξ : Ω → Fin n → Transmission) (T : Ω → Fin n → ℝ)
    (hξ : HasLaw ξ (Measure.pi fun _ : Fin n => transmissionLaw R k G) P)
    (hT : Measurable T) (hTξ : IndepFun T ξ P) :
    (∀ᵐ x ∂transmissionLaw R k G,
      cumulative x 0 = 1 ∧ ∀ t : ℝ, (casesBy x t).Finite) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ, (forestCasesBy n (ξ ω) (T ω) t).Finite) ∧
    iIndepFun (fun i : Fin n => fun ω => cumulative (ξ ω i)) P ∧
    (∀ i : Fin n, HasLaw (fun ω => cumulative (ξ ω i))
      (Measure.map cumulative (transmissionLaw R k G)) P) ∧
    IndepFun T (fun ω i => cumulative (ξ ω i)) P ∧
    IdentDistrib (fun ω => (T ω, forestCumulative n (ξ ω) (T ω)))
      (fun ω => (T ω, fun t : ℝ => ∑ i : Fin n, cumulative (ξ ω i) (t - T ω i))) P P ∧
    HasLaw (fun ω => ∑ i : Fin n, (ξ ω i []).1)
      (if n = 0 then Measure.dirac 0 else nbOffspring ((n : ℝ) * R) ((n : ℝ) * k)) P ∧
    IsLeast {s : ℝ | s ∈ Icc 0 1 ∧ nbPgf R k s = s} (extinctionProb (nbOffspring R k)) ∧
    P.real {ω | forestExtinct n (ξ ω)} = (extinctionProb (nbOffspring R k)) ^ n

end WantedExt.Biology.SuperpositionWanted
