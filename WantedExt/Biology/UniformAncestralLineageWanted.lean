/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Reproduction along a uniformly sampled ancestral lineage

Independent branching noise specifies the genealogy and its uniform terminal sample.
-/

@[expose] public section

namespace WantedExt.Biology.UniformAncestralLineageWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- Independent lifetime and offspring coordinates at each vertex. In an address `i :: a`,
`a` is the parent and `i` is the child's index; the root is `[]`. -/
abbrev BranchingNoise := List ℕ → ℝ × ℕ

/-- For `r > 0` and probability measure `p`, independent exponential-rate-`r` lifetimes
and offspring draws of law `p`. The two coordinates at each vertex are independent as well.
Outside that parameter domain, `infinitePi` retains its totalized definition. -/
noncomputable def noiseLaw (r : ℝ) (p : Measure ℕ) : Measure BranchingNoise :=
  Measure.infinitePi (fun _ : List ℕ => (expMeasure r).prod p)

/-- Birth time, obtained by adding the lifetimes of strict ancestors. -/
def birthTime (u : BranchingNoise) : List ℕ → ℝ
  | [] => 0
  | _ :: a => birthTime u a + (u a).1

/-- Vertices actually present in the branching tree, as determined by offspring counts. -/
def isVertex (u : BranchingNoise) : List ℕ → Prop
  | [] => True
  | i :: a => isVertex u a ∧ i < (u a).2

/-- Vertices born by `T`; finiteness of this set expresses nonexplosion through `T`. -/
def bornBy (T : ℝ) (u : BranchingNoise) : Set (List ℕ) :=
  {a | isVertex u a ∧ birthTime u a ≤ T}

/-- Extant vertices, with the parent replaced by its children at the end of its lifetime.
The empty finset is a totalized value when the extant set is infinite. -/
noncomputable def extant (t : ℝ) (u : BranchingNoise) : Finset (List ℕ) := by
  classical
  let A := {a | isVertex u a ∧ birthTime u a ≤ t ∧ t < birthTime u a + (u a).1}
  exact if h : A.Finite then h.toFinset else ∅

/-- Population size in the explicitly generated tree. -/
noncomputable def population (t : ℝ) (u : BranchingNoise) : ℕ :=
  (extant t u).card

/-- A reproduction event records absolute time and offspring count. -/
abbrev ReproductionEvent := ℝ × ℕ

/-- Chronologically ordered reproduction events of the strict ancestors of a vertex. -/
def ancestralEvents (u : BranchingNoise) : List ℕ → List ReproductionEvent
  | [] => []
  | _ :: a => ancestralEvents u a ++ [(birthTime u a + (u a).1, (u a).2)]

/-- Finite event sequences, with the standard measurable structure on a dependent sum. -/
abbrev Lineage := (j : ℕ) × (Fin j → ReproductionEvent)

/-- The ancestral event sequence of a specified terminal vertex. -/
def vertexLineage (u : BranchingNoise) (a : List ℕ) : Lineage :=
  let h := ancestralEvents u a
  ⟨h.length, fun i => h.get i⟩

/-- Uniform sampling among extant vertices. Each vertex, including vertices with identical
event sequences, contributes weight `1 / population T u`; extinction gives the zero measure. -/
noncomputable def uniformLineageLaw (T : ℝ) (u : BranchingNoise) : Measure Lineage :=
  (population T u : ℝ≥0∞)⁻¹ •
    ∑ a ∈ extant T u, Measure.dirac (vertexLineage u a)

/-- An event coordinate, with a default used only outside the sequence's length. -/
def eventAt (h : Lineage) (i : ℕ) : ReproductionEvent :=
  if hi : i < h.1 then h.2 ⟨i, hi⟩ else (0, 0)

/-- The size-`k` time-dependent intensity `r * k * p_k * F_{T-t}(s)^(k-1)`, with `p_k = p.real {k}`.
-/
noncomputable def lineageIntensity (r : ℝ) (p : Measure ℕ) (F : ℝ → ℝ → ℝ)
    (T s t : ℝ) (k : ℕ) : ℝ :=
  r * k * p.real {k} * F (T - t) s ^ (k - 1)

/-- Marked intensity on `(0,T) × ℕ`, relative to Lebesgue time and counting measure on sizes, with
density `lineageIntensity r p F T s t k` at `(t, k)`. Size zero has zero intensity. The time
endpoints have no atoms. -/
noncomputable def markedIntensity (r : ℝ) (p : Measure ℕ) (F : ℝ → ℝ → ℝ)
    (T s : ℝ) : Measure ReproductionEvent :=
  ((volume.restrict (Set.Ioo 0 T)).prod (Measure.count : Measure ℕ)).withDensity
    (fun e => ENNReal.ofReal (lineageIntensity r p F T s e.1 e.2))

/-- Mixing measure with density `F_T'(s) / (1 - F_T(0))` on `(0,1)`.
Endpoint derivative values play no role in this absolutely continuous measure. -/
noncomputable def mixingLaw (F : ℝ → ℝ → ℝ) (T : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 1)).withDensity
    (fun s => ENNReal.ofReal (deriv (F T) s / (1 - F T 0)))

/-- The law of the times of exactly `j` reproduction events of the given sizes: density
`exp(-r*T)/(1-F_T(0)) * ∫₀¹ ∏ᵢ lineageIntensity r p F T s (tᵢ) (sizesᵢ) ds` on
`0 < t₁ < ⋯ < tⱼ < T`, and `0` elsewhere; for `j = 0` the domain is the singleton empty tuple. There
is no factorial because the times are ordered. -/
noncomputable def jointTimeLaw (r : ℝ) (p : Measure ℕ) (F : ℝ → ℝ → ℝ)
    (T : ℝ) (j : ℕ) (sizes : Fin j → ℕ) : Measure (Fin j → ℝ) := by
  classical
  exact (volume : Measure (Fin j → ℝ)).withDensity (fun t =>
    if (∀ i, t i ∈ Set.Ioo 0 T) ∧ StrictMono t then
      ENNReal.ofReal (Real.exp (-r * T) / (1 - F T 0) *
        ∫ s in Set.Ioo 0 1, ∏ i, lineageIntensity r p F T s (t i) (sizes i))
    else 0)

/-- Cheek–Johnston's uniform ancestral lineage law for a continuous-time
Bienaymé–Galton–Watson tree started from one individual, with independent rate-`r` lifetimes
and offspring distribution `p`. The hypothesis `hfinite` makes explicit that the genealogy
has finitely many births through the observation time, as required for a finite population
and a uniform terminal sample. No criticality or finite offspring-mean assumption is imposed.

Condition on survival at `T` and uniformly choose an extant vertex. Its ordered events have
the joint density `exp(-r*T)/(1-F_T(0)) * ∫₀¹ ∏ᵢ r*ℓᵢ*p_ℓᵢ*F_(T-tᵢ)(s)^(ℓᵢ-1) ds`.
Equivalently, mix the marked Poisson law with intensity `markedIntensity` against the
probability density `F_T'(s)/(1-F_T(0))`. Restrictions to distinct positive offspring sizes
are independent Poisson processes. Size-zero events are absent. The open time and mixing
intervals specify the same laws as the closed intervals, since their endpoints have zero mass.
The measurability, positive survival and finite intensities needed by these laws are conclusions.

David Cheek and Samuel G. G. Johnston, "Ancestral reproductive bias in branching processes",
Journal of Mathematical Biology 86 (2023), 70, Theorems 2.1–2.2,
https://doi.org/10.1007/s00285-023-01907-7; preprint arXiv:2205.13875,
https://doi.org/10.48550/arXiv.2205.13875. -/
public theorem_wanted uniform_ancestral_lineage_law
    (r : ℝ) (p : Measure ℕ) [IsProbabilityMeasure p] (T : ℝ)
    (hr : 0 < r) (hT : 0 ≤ T)
    (hfinite : ∀ᵐ u ∂noiseLaw r p, (bornBy T u).Finite) :
    let P := noiseLaw r p
    let F := fun t => MathlibExt.Probability.pgf (population t) P
    let H := (cond P {u | 1 ≤ population T u}).bind (uniformLineageLaw T)
    Measurable (uniformLineageLaw T) ∧
    (∀ t ∈ Set.Icc 0 T, Measurable (population t)) ∧
    (∀ᵐ u ∂P, population 0 u = 1) ∧
    0 < 1 - F T 0 ∧
    P.real {u | 1 ≤ population T u} = 1 - F T 0 ∧
    IsProbabilityMeasure H ∧
    IsProbabilityMeasure (mixingLaw F T) ∧
    (∀ s ∈ Set.Ioo 0 1, DifferentiableAt ℝ (F T) s ∧ 0 < deriv (F T) s) ∧
    (∀ (j : ℕ) (sizes : Fin j → ℕ), (∀ i, 1 ≤ sizes i) →
      Measure.map (fun h : Lineage => fun i : Fin j => (eventAt h i.val).1)
        (H.restrict {h | h.1 = j ∧ ∀ i : Fin j, (eventAt h i.val).2 = sizes i}) =
      jointTimeLaw r p F T j sizes) ∧
    H {h | ∃ i : Fin h.1, (h.2 i).2 = 0} = 0 ∧
    ∃ Q : ℝ → Measure (Measure ReproductionEvent), Measurable Q ∧
      (∀ s ∈ Set.Ioo 0 1,
        ∃ hi : IsFiniteMeasure (markedIntensity r p F T s),
          letI := hi
          Q s = MathlibExt.Probability.PoissonPointProcess.poissonPointProcess
            (markedIntensity r p F T s) ∧
          ∀ (m : ℕ) (sizes : Fin m → ℕ), Function.Injective sizes →
            (∀ i, 1 ≤ sizes i) →
            Measure.map (fun η : Measure ReproductionEvent => fun i : Fin m =>
              η.restrict {e | e.2 = sizes i}) (Q s) =
            Measure.pi (fun i : Fin m =>
              MathlibExt.Probability.PoissonPointProcess.poissonPointProcess
                ((markedIntensity r p F T s).restrict {e | e.2 = sizes i}))) ∧
      Measure.map (fun h : Lineage =>
        MathlibExt.Probability.PoissonPointProcess.countingMeasure h.2) H =
        (mixingLaw F T).bind Q

end WantedExt.Biology.UniformAncestralLineageWanted
