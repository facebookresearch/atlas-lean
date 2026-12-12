/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PairedSample

/-!
# The Two-Two model with a constant ancestral size

Two gene copies are sampled from each of two populations that split from a panmictic ancestor of
constant size. This file records the seven-parameter family of first-order configuration
probabilities of the Two-Two (TT) method, the estimators obtained by equating them with observed
site counts, and the composite likelihood those probabilities define. Times are in generations
unless converted to years by `twoTwoYears`.

Source: P. Sjödin, J. McKenna and M. Jakobsson, “Estimating divergence times from DNA
sequences”, *Genetics* 217 (2021), iyab008, section “Assuming a constant ancestral population
size (“TT”)”, equations (3) and (4), numbered as in the journal text (PMC8049563),
<https://doi.org/10.1093/genetics/iyab008>.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.PairedSample

/-- The seven parameters of the TT model with a constant ancestral size, with mutation rate `μ`
absorbed: `α₁` and `α₂` are the probabilities that the two sampled lineages of population 1 and
population 2 do not coalesce before their split; `θ = μ N_A` where `N_A` is the ancestral size in
chromosomes; `T₁ = μ t₁` and `T₂ = μ t₂` are the split times of the two branches in units of
`1/μ` generations, and `V₁ = μ ν₁` and `V₂ = μ ν₂` the expected coalescence times within each
daughter branch, given that the pair coalesces, in the same units. The structure carries no
constraint; `TwoTwoParams.Admissible` states the ranges of the model.

Source: P. Sjödin, J. McKenna and M. Jakobsson, “Estimating divergence times from DNA
sequences”, *Genetics* 217 (2021), iyab008, section “Assuming a constant ancestral population
size (“TT”)”, <https://doi.org/10.1093/genetics/iyab008>. -/
structure TwoTwoParams where
  /-- Probability that the two lineages of population 1 do not coalesce before the split. -/
  α₁ : ℝ
  /-- Probability that the two lineages of population 2 do not coalesce before the split. -/
  α₂ : ℝ
  /-- The ancestral coalescent scale `θ = μ N_A`. -/
  θ : ℝ
  /-- The split time `T₁ = μ t₁` of branch 1. -/
  T₁ : ℝ
  /-- The within-branch coalescence time `V₁ = μ ν₁` of branch 1. -/
  V₁ : ℝ
  /-- The split time `T₂ = μ t₂` of branch 2. -/
  T₂ : ℝ
  /-- The within-branch coalescence time `V₂ = μ ν₂` of branch 2. -/
  V₂ : ℝ

/-- The model's parameters from per-generation data and a mutation rate `μ`: `α₁ α₂` survival
probabilities, `N` the constant ancestral size `N_A` in chromosomes, `t₁ t₂` the split times and
`ν₁ ν₂` the mean coalescence times within the daughter branches, all in generations. The
parameters are `θ = μ N`, `T₁ = μ t₁`, `T₂ = μ t₂`, `V₁ = μ ν₁` and `V₂ = μ ν₂`.

Source: Sjödin, McKenna and Jakobsson, *Genetics* 217 (2021), iyab008, section “Assuming a
constant ancestral population size (“TT”)”, where `θ = μ N_A` and `T₁ = μ t₁`, `T₂ = μ t₂`,
`V₁ = μ ν₁`, `V₂ = μ ν₂` are set. -/
noncomputable def TwoTwoParams.scaled (μ α₁ α₂ N t₁ ν₁ t₂ ν₂ : ℝ) : TwoTwoParams :=
  ⟨α₁, α₂, μ * N, μ * t₁, μ * ν₁, μ * t₂, μ * ν₂⟩

/-- The seven first-order probabilities of the configurations `O₁,₀, O₀,₁, O₂,₀, O₀,₂, O₁,₁,
O₂,₁, O₁,₂`, as functions of the parameters. They are
`p₁,₀ = 2α₁T₁ + 2(1−α₁)V₁ + α₁(4−α₂)θ/3`, `p₂,₀ = (1−α₁)(T₁−V₁) + (6−4α₁−2α₂+α₁α₂)θ/6`,
`p₁,₁ = 2α₁α₂θ/3`, `p₂,₁ = (2−α₁)α₂θ/3`, and, for population 2,
`p₀,₁ = 2α₂T₂ + 2(1−α₂)V₂ + α₂(4−α₁)θ/3`,
`p₀,₂ = (1−α₂)(T₂−V₂) + (6−2α₁−4α₂+α₁α₂)θ/6`, `p₁,₂ = (2−α₂)α₁θ/3`.
These are first-order terms in the mutation rate, not exact finite-rate probabilities.

Source: Sjödin, McKenna and Jakobsson, *Genetics* 217 (2021), iyab008, section “Assuming a
constant ancestral population size (“TT”)”, the displayed formulas for `p₁,₀, p₀,₁, p₂,₀, p₀,₂,
p₁,₁, p₂,₁, p₁,₂` following the definition of `θ`. -/
noncomputable def TwoTwoParams.prob (q : TwoTwoParams) : Pattern → ℝ
  | .p10 => 2 * q.α₁ * q.T₁ + 2 * (1 - q.α₁) * q.V₁ + q.α₁ * (4 - q.α₂) * q.θ / 3
  | .p01 => 2 * q.α₂ * q.T₂ + 2 * (1 - q.α₂) * q.V₂ + q.α₂ * (4 - q.α₁) * q.θ / 3
  | .p20 => (1 - q.α₁) * (q.T₁ - q.V₁) + (6 - 4 * q.α₁ - 2 * q.α₂ + q.α₁ * q.α₂) * q.θ / 6
  | .p02 => (1 - q.α₂) * (q.T₂ - q.V₂) + (6 - 2 * q.α₁ - 4 * q.α₂ + q.α₁ * q.α₂) * q.θ / 6
  | .p11 => 2 * q.α₁ * q.α₂ * q.θ / 3
  | .p21 => (2 - q.α₁) * q.α₂ * q.θ / 3
  | .p12 => (2 - q.α₂) * q.α₁ * q.θ / 3

/-- The ranges of the model's parameters: `α₁, α₂ ∈ [0,1]` are probabilities, `θ = μ N_A ≥ 0`,
the within-branch coalescence times satisfy `0 ≤ V₁ ≤ T₁` and `0 ≤ V₂ ≤ T₂` (a coalescence age
lies between zero and the split time), and the seven polymorphic probabilities `prob` add up to
at most one, so that `1 − ∑ prob`, the probability of the two monomorphic configurations
`O₀,₀` and `O₂,₂` together, is nonnegative. The source does not list these ranges; this is the
natural reading of the model's parameters, used where a likelihood is maximized.

Source: Sjödin, McKenna and Jakobsson, *Genetics* 217 (2021), iyab008, section “Assuming a
constant ancestral population size (“TT”)”, for the parameters; the ranges are not from the
source. -/
def TwoTwoParams.Admissible (q : TwoTwoParams) : Prop :=
  0 ≤ q.α₁ ∧ q.α₁ ≤ 1 ∧ 0 ≤ q.α₂ ∧ q.α₂ ≤ 1 ∧ 0 ≤ q.θ ∧ 0 ≤ q.V₁ ∧ q.V₁ ≤ q.T₁ ∧ 0 ≤ q.V₂ ∧
    q.V₂ ≤ q.T₂ ∧ ∑ p, q.prob p ≤ 1

/-- The Two-Two estimators from observed site counts. Here `m p` is the number `mᵢ,ⱼ` of sites in
the configuration `Oᵢ,ⱼ` and `mtot` the total number of sites `m_tot`. The formulas are
`α̂₁ = 2m₁,₁/(2m₂,₁ + m₁,₁)`, `α̂₂ = 2m₁,₁/(2m₁,₂ + m₁,₁)`,
`θ̂ = (3/(8 m_tot)) (2m₂,₁ + m₁,₁)(2m₁,₂ + m₁,₁)/m₁,₁`,
`T̂₁ = (m₁,₀/2 + m₂,₀ − (2m₂,₁ + m₁,₁)(6m₁,₂ + m₁,₁)/(8m₁,₁))/m_tot`,
`V̂₁ = ((m₁,₀ + m₁,₂)/2 − m₁,₁(2m₂,₀ − m₁,₂)/(2m₂,₁ − m₁,₁))/m_tot`, and `T̂₂, V̂₂` by exchanging
the two index positions in `T̂₁, V̂₁`. Division in `ℝ` is total, so the values at zero
denominators (`m₁,₁ = 0`, `2m₂,₁ = m₁,₁` or `2m₁,₂ = m₁,₁`) are not estimates; the statements about
these estimators assume the denominators are nonzero.

Source: Sjödin, McKenna and Jakobsson, *Genetics* 217 (2021), iyab008, section “Assuming a
constant ancestral population size (“TT”)”, equation (3). -/
noncomputable def TwoTwoParams.ofCounts (m : Pattern → ℕ) (mtot : ℕ) : TwoTwoParams where
  α₁ := 2 * m .p11 / (2 * m .p21 + m .p11)
  α₂ := 2 * m .p11 / (2 * m .p12 + m .p11)
  θ := 3 / (8 * mtot) * ((2 * m .p21 + m .p11) * (2 * m .p12 + m .p11) / m .p11)
  T₁ := (m .p10 / 2 + m .p20 -
    (2 * m .p21 + m .p11) * (6 * m .p12 + m .p11) / (8 * m .p11)) / mtot
  V₁ := ((m .p10 + m .p12) / 2 - m .p11 * (2 * m .p20 - m .p12) / (2 * m .p21 - m .p11)) / mtot
  T₂ := (m .p01 / 2 + m .p02 -
    (6 * m .p21 + m .p11) * (2 * m .p12 + m .p11) / (8 * m .p11)) / mtot
  V₂ := ((m .p01 + m .p21) / 2 - m .p11 * (2 * m .p02 - m .p21) / (2 * m .p12 - m .p11)) / mtot

/-- The composite likelihood of site counts `m` among `mtot` sites under parameters `q`: sites are
treated as independent, each site contributes the probability of its configuration, and the
`mtot − ∑ m p` sites in the two monomorphic configurations, together, contribute the probability
`1 − ∑ prob`. The multinomial coefficient, constant in `q`, is omitted. The natural-number
subtraction is the number of residual sites when `∑ m p ≤ mtot`.

Source: Sjödin, McKenna and Jakobsson, *Genetics* 217 (2021), iyab008, section “Assuming a
constant ancestral population size (“TT”)”, which equates the observed configuration frequencies
with the probabilities `p₁,₀, …, p₁,₂` and the identity `p₀,₀ + p₂,₂ = 1 − ∑ pᵢ,ⱼ` of the
preceding model equations. -/
noncomputable def twoTwoCompositeLikelihood (m : Pattern → ℕ) (mtot : ℕ) (q : TwoTwoParams) :
    ℝ :=
  (∏ p, q.prob p ^ m p) * (1 - ∑ p, q.prob p) ^ (mtot - ∑ p, m p)

/-- A divergence time in years from a rate-scaled time `T = μ t` in units of generations:
`G T / μ = G t` for generation time `G` (in years) and mutation rate `μ` per site per
generation.

Source: Sjödin, McKenna and Jakobsson, *Genetics* 217 (2021), iyab008, section “Assuming a
constant ancestral population size (“TT”)”, equation (4), which defines `t̂ᵢ = G T̂ᵢ / μ` for the
generation time `G`. -/
noncomputable def twoTwoYears (G μ T : ℝ) : ℝ := G * T / μ

end Domains.Biology.PopulationGenetics.PairedSample
