/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.Kingman
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace WantedExt.Biology.SampleConfigurationProbabilitiesWanted

noncomputable section

/-- The measurable disjoint union of finite coalescence times and a no-coalescence state. -/
instance : MeasurableSpace (Option ℝ) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0, 0} ℝ) inferInstance

/-- The seven segregating configurations of two copies from each population. -/
def configurations : Finset (ℕ × ℕ) :=
  {(1, 0), (2, 0), (0, 1), (0, 2), (1, 1), (2, 1), (1, 2)}

/-- `none` means no daughter-branch coalescence; `some s` means coalescence at generation `s`. -/
def BranchSupported (t : ℝ) (B : Measure (Option ℝ)) : Prop :=
  0 ≤ t ∧ ∀ᵐ c ∂B, ∀ s, c = some s → s ∈ Set.Icc 0 t

/-- Probability of reaching the ancestral population with two lineages. -/
def survival (B : Measure (Option ℝ)) : ℝ := B.real {none}

/-- Conditional mean coalescence time; zero when within-branch coalescence has probability zero. -/
def meanCoalescence (B : Measure (Option ℝ)) : ℝ :=
  ∫ c, c.getD 0 ∂B[|{c | c.isSome}]

/-- Daughter-branch length subtending the indicated numbers of sampled copies. -/
def daughterLength (t : ℝ) (c : Option ℝ) (single double q : ℕ × ℕ) : ℝ :=
  2 * c.getD t * (if q = single then 1 else 0) +
    (if c.isSome then t - c.getD 0 else 0) * (if q = double then 1 else 0)

/-- Four ancestral slots; empty slots implement restriction to the surviving sampled lineages. -/
def entry (c₁ c₂ : Option ℝ) : List (ℕ × ℕ) :=
  (if c₁.isSome then [(2, 0), (0, 0)] else [(1, 0), (1, 0)]) ++
    (if c₂.isSome then [(0, 2), (0, 0)] else [(0, 1), (0, 1)])

/-- Unordered pairs of distinct lineage indices. -/
def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (i < ·)).map fun j => (i, j)

/-- Merge a pair of lineages, adding their numbers of descendants in the two populations. -/
def merge (xs : List (ℕ × ℕ)) (ij : ℕ × ℕ) : List (ℕ × ℕ) :=
  let x := xs[ij.1]?.getD (0, 0)
  let y := xs[ij.2]?.getD (0, 0)
  ((xs.eraseIdx ij.2).eraseIdx ij.1) ++ [(x.1 + y.1, x.2 + y.2)]

/-- Expected ancestral class length, averaging uniformly over the six then three merger pairs. -/
def ancestralLength (H : ℕ → ℝ) (xs : List (ℕ × ℕ)) (q : ℕ × ℕ) : ℝ :=
  H 4 * (xs.count q : ℝ) +
    ((pairs 4).map fun ij =>
      let ys := merge xs ij
      H 3 * (ys.count q : ℝ) +
        ((pairs 3).map fun kl => H 2 * ((merge ys kl).count q : ℝ)).sum / 3).sum / 6

/-- Class length averaged over ancestral topology; all times are in generations. -/
def familyLength (t₁ t₂ : ℝ) (H : ℕ → ℝ) (c₁ c₂ : Option ℝ) (q : ℕ × ℕ) : ℝ :=
  daughterLength t₁ c₁ (1, 0) (2, 0) q +
    daughterLength t₂ c₂ (0, 1) (0, 2) q + ancestralLength H (entry c₁ c₂) q

/-- A generation-time clock applied to the existing four-lineage Kingman coalescent. -/
def holdingTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (K : KingmanTimes P 4) (g : ℝ → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  g (∑ j ∈ Finset.Icc k 4, K.T j ω) - g (∑ j ∈ Finset.Icc (k + 1) 4, K.T j ω)

/-- Expected class length for independent daughter branches and ancestral holding times. -/
def expectedLength {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B₁ B₂ : Measure (Option ℝ)) (K : KingmanTimes P 4) (g : ℝ → ℝ)
    (t₁ t₂ : ℝ) (q : ℕ × ℕ) : ℝ :=
  ∫ x, familyLength t₁ t₂ (fun k => holdingTime K g k x.1) x.2.1 x.2.2 q
    ∂P.prod (B₁.prod B₂)

/-- Equality up to an error `o(μ)` as the positive mutation rate tends to zero. -/
def FirstOrder (p f : ℝ → ℝ) : Prop :=
  (fun μ => p μ - f μ) =o[𝓝[>] (0 : ℝ)] (fun μ => μ)

/-- Table 2, with all population-indexed parameters exchanged for the three swapped classes. -/
def formula (α₁ α₂ ν₁ ν₂ t₁ t₂ μ : ℝ) (τ : ℕ → ℝ) : ℕ × ℕ → ℝ
  | (1, 0) => 2 * (1 - α₁) * μ * ν₁ + 2 * α₁ * (μ * t₁ + τ 4) +
      1 / 9 * α₁ * (4 - α₂) * (2 * τ 2 + 3 * τ 3) - 1 / 3 * α₁ * τ 2
  | (2, 0) => (1 - α₁) * (μ * t₁ + τ 4 - μ * ν₁) +
      1 / 18 * (5 - 4 * α₁ - α₂ + α₁ * α₂) * (2 * τ 2 + 3 * τ 3) +
      1 / 6 * (α₁ - α₂) * τ 2
  | (1, 1) => 2 / 9 * α₁ * α₂ * (2 * τ 2 + 3 * τ 3)
  | (2, 1) => 1 / 9 * α₂ * (1 - α₁) * (2 * τ 2 + 3 * τ 3) + 1 / 3 * α₂ * τ 2
  | (0, 1) => 2 * (1 - α₂) * μ * ν₂ + 2 * α₂ * (μ * t₂ + τ 4) +
      1 / 9 * α₂ * (4 - α₁) * (2 * τ 2 + 3 * τ 3) - 1 / 3 * α₂ * τ 2
  | (0, 2) => (1 - α₂) * (μ * t₂ + τ 4 - μ * ν₂) +
      1 / 18 * (5 - 4 * α₂ - α₁ + α₁ * α₂) * (2 * τ 2 + 3 * τ 3) +
      1 / 6 * (α₂ - α₁) * τ 2
  | (1, 2) => 1 / 9 * α₁ * (1 - α₂) * (2 * τ 2 + 3 * τ 3) + 1 / 3 * α₁ * τ 2
  | _ => 0

/-- Sample-configuration probabilities for two copies per population. Daughter branches of
durations `t₁,t₂` have no migration between them; their independent laws `B₁,B₂` allow arbitrary
size changes and internal structure. `survival Bₖ` is `αₖ`, and `meanCoalescence Bₖ` is `νₖ`.
Conditioning on a null coalescence event gives `νₖ = 0`, harmless because its contribution is
multiplied by `1 - αₖ`.

The panmictic ancestor uses the existing `KingmanTimes` with uniform pair mergers, independent
of the daughter branches. The continuous increasing clock `g`, with `g 0 = 0`, converts
normalized coalescent time to generations and permits changing ancestral size. Empty ancestral
slots use sampling consistency to represent two or three surviving lineages inside a
four-lineage genealogy. The standard constant-size instance is `g u = 2 * N * u`, whose means
are supplied by `KingmanTimes.integral_T`; no constant-size assumption is imposed here.
Finite expected holding times are explicit integrability hypotheses.

`C μ s` counts derived copies at site `s`, with independent identically distributed sites of
law `Q μ`. Thus `p μ q = Q μ {ω | C μ 0 ω = q}` is an actual configuration probability.
`hMutation` is the first-order infinite-sites mutation assumption: the probability of a class
equals `μ` times its expected subtending length, up to `o(μ)`. It specifies mutation on the
genealogy rather than any of the seven parameter formulas.

The conclusion gives all seven Table 2 expressions and Equation 2 to first order as `μ → 0⁺`.
Its final clause exhibits the non-identifiability: shifting both daughter durations by `δ`
and replacing `τ₄` by `τ₄ - μ δ` preserves every expression. There are eight scalar unknowns
(`α₁,α₂,ν₁,ν₂,μt₁,μt₂,τ₂,τ₃` after absorbing `τ₄` into the durations) and only seven
configuration equations, so estimation needs extra assumptions, such as constant ancestral
size or an outgroup.

Source: P. Sjödin, J. McKenna and M. Jakobsson, "Estimating divergence times from DNA sequences",
Genetics 217 (2021), iyab008, Theory, Table 2, Equations 1–2 and Appendix,
https://doi.org/10.1093/genetics/iyab008. -/
public theorem_wanted sampleConfigurationProbabilities
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B₁ B₂ : Measure (Option ℝ)) [IsProbabilityMeasure B₁] [IsProbabilityMeasure B₂]
    (K : KingmanTimes P 4) (g : ℝ → ℝ)
    (hg : Continuous g) (hgmono : StrictMono g) (hgzero : g 0 = 0)
    (hH : ∀ k ∈ Finset.Icc 2 4, Integrable (holdingTime K g k) P)
    (t₁ t₂ : ℝ) (hB₁ : BranchSupported t₁ B₁) (hB₂ : BranchSupported t₂ B₂)
    (Q : ℝ → Measure S) (hQ : ∀ μ, IsProbabilityMeasure (Q μ))
    (C : ℝ → ℕ → S → ℕ × ℕ)
    (hC : ∀ μ s, Measurable (C μ s))
    (hCounts : ∀ μ s, ∀ᵐ ω ∂Q μ, (C μ s ω).1 ≤ 2 ∧ (C μ s ω).2 ≤ 2)
    (hSites : ∀ μ, iIndepFun (C μ) (Q μ))
    (hIdentical : ∀ μ s, Measure.map (C μ s) (Q μ) = Measure.map (C μ 0) (Q μ))
    (hMutation : ∀ q ∈ configurations,
      FirstOrder (fun μ => (Q μ).real {ω | C μ 0 ω = q})
        (fun μ => μ * expectedLength P B₁ B₂ K g t₁ t₂ q)) :
    let α₁ := survival B₁
    let α₂ := survival B₂
    let ν₁ := meanCoalescence B₁
    let ν₂ := meanCoalescence B₂
    let τ := fun μ k => μ * ∫ ω, holdingTime K g k ω ∂P
    let p := fun μ q => (Q μ).real {ω | C μ 0 ω = q}
    (∀ q ∈ configurations,
      FirstOrder (fun μ => p μ q) (fun μ => formula α₁ α₂ ν₁ ν₂ t₁ t₂ μ (τ μ) q)) ∧
    FirstOrder
      (fun μ => 1 / 2 * (p μ (1, 0) - p μ (0, 1)) +
        (p μ (2, 0) - p μ (0, 2)) + 1 / 2 * (p μ (2, 1) - p μ (1, 2)))
      (fun μ => μ * (t₁ - t₂)) ∧
    (∀ μ δ : ℝ, ∀ q ∈ configurations,
      formula α₁ α₂ ν₁ ν₂ (t₁ + δ) (t₂ + δ) μ
        (fun k => if k = 4 then τ μ 4 - μ * δ else τ μ k) q =
      formula α₁ α₂ ν₁ ν₂ t₁ t₂ μ (τ μ) q)

end

end WantedExt.Biology.SampleConfigurationProbabilitiesWanted
