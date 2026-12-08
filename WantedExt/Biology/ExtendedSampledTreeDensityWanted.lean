/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Density of oriented extended sampled trees on stratigraphic ranges -/

@[expose] public section

namespace WantedExt.Biology.ExtendedSampledTreeDensityWanted

open scoped BigOperators

/-- A sampled species, with times measured before the present: `b` is the time its lineage
branched off, `o` and `y` are the times of its oldest and youngest samples, `d` is its extinction
time (`0` if it survives), `fossils` lists its fossil ages from oldest to youngest, and
`extantSample` records a sample at the present. Its extended range is `[d,o]`. -/
structure StratigraphicRange where
  b : ℝ
  o : ℝ
  y : ℝ
  d : ℝ
  fossils : List ℝ
  extantSample : Bool

/-- An oriented reconstructed tree on `n` sampled species. `parent` keeps which sampled
ancestral lineage continues when a descendant buds off; it does not identify the two daughters. -/
structure ExtendedSampledTree (n : ℕ) where
  ranges : Fin n → StratigraphicRange
  parent : Fin n → Option (Fin n)

/-- Number of fossil samples, including the endpoints of fossil-bearing ranges. -/
def fossilCount {n : ℕ} (T : ExtendedSampledTree n) : ℕ :=
  ∑ i, (T.ranges i).fossils.length

/-- Number of species extinct before the present. -/
noncomputable def extinctCount {n : ℕ} (T : ExtendedSampledTree n) : ℕ :=
  (Finset.univ.filter fun i => 0 < (T.ranges i).d).card

/-- Number of ranges with a sampled extant individual. -/
def extantCount {n : ℕ} (T : ExtendedSampledTree n) : ℕ :=
  (Finset.univ.filter fun i => (T.ranges i).extantSample = true).card

/-- A finite, nonempty oriented range tree originating at `x₀ ≥ 0`. Range `0` is the unique
founding range without a parent, with `b = x₀`; every other range `i` has a parent `j` listed
before it, and its birth time lies on the parent's line: `d_j ≤ b_i ≤ b_j`. Each range has
`0 ≤ d ≤ y ≤ o ≤ b ≤ x₀`; its fossil ages are distinct, positive, listed from oldest to youngest
and lie in `[y,o]`; `o` is a fossil age, or the range is sampled only at the present with `o = 0`;
a range with an extant sample has `d = y = 0`, any other range has `y` among its fossil ages.
If `μ = 0` no range has `d > 0`, and if `ρ = 1` every range with `d = 0` has an extant sample. -/
def Admissible {n : ℕ} (μ ρ x₀ : ℝ) (T : ExtendedSampledTree n) : Prop :=
  0 < n ∧ 0 ≤ x₀ ∧
  (∀ i, (T.parent i = none ↔ i.val = 0) ∧
    (T.parent i = none → (T.ranges i).b = x₀) ∧
    (∀ j, T.parent i = some j → j.val < i.val ∧
      (T.ranges j).d ≤ (T.ranges i).b ∧ (T.ranges i).b ≤ (T.ranges j).b)) ∧
  (∀ i, let r := T.ranges i
    0 ≤ r.d ∧ r.d ≤ r.y ∧ r.y ≤ r.o ∧ r.o ≤ r.b ∧ r.b ≤ x₀ ∧
    r.fossils.Pairwise (fun s t => t < s) ∧
    (∀ t ∈ r.fossils, 0 < t ∧ r.y ≤ t ∧ t ≤ r.o) ∧
    (r.o ∈ r.fossils ∨ (r.extantSample = true ∧ r.o = 0)) ∧
    (if r.extantSample = true then r.d = 0 ∧ r.y = 0 else r.y ∈ r.fossils)) ∧
  (μ = 0 → ∀ i, (T.ranges i).d = 0) ∧
  (ρ = 1 → ∀ i, (T.ranges i).d = 0 → (T.ranges i).extantSample = true)

/-- First-event recursion for the probability of no sampled descendant, truncated by
speciation depth. The first event has rate `lam + μ + ψ`; death contributes `μ`, a bud contributes
`lam` times the two daughter probabilities, and a fossil contributes zero. An event-free survivor
is unsampled with probability `1 - ρ`. Truncation zero assigns zero to unresolved lineages. -/
noncomputable def noSampleApprox (lam μ ψ ρ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | depth + 1, t =>
      Real.exp (-(lam + μ + ψ) * t) * (1 - ρ) +
        ∫ s in (0 : ℝ)..t, Real.exp (-(lam + μ + ψ) * s) *
          (μ + lam * noSampleApprox lam μ ψ ρ depth (t - s) ^ 2)

/-- Probability that a lineage leaves no sample, obtained by exhausting finite speciation
depths in the first-event recursion. The probability interpretation is for nonnegative time,
`lam,ψ > 0`, `μ ≥ 0` and `0 < ρ ≤ 1`; real supremum is totalized otherwise. -/
noncomputable def noSampleProbability (lam μ ψ ρ t : ℝ) : ℝ :=
  sSup (Set.range fun depth => noSampleApprox lam μ ψ ρ depth t)

/-- Backward-equation transition factor on an extended range,
`exp (∫ t in a..b, -(lam + μ + ψ) + lam * noSampleProbability lam μ ψ ρ t)`, used from `d` to `o`.
Only unobserved buds with no sampled descendants are permitted, giving one speciation
contribution. -/
noncomputable def extendedRangeFactor (lam μ ψ ρ a b : ℝ) : ℝ :=
  Real.exp (∫ t in a..b, -(lam + μ + ψ) + lam * noSampleProbability lam μ ψ ρ t)

/-- Backward-equation transition factor above the oldest sample,
`exp (∫ t in a..b, -(lam + μ + ψ) + 2 * lam * noSampleProbability lam μ ψ ρ t)`, used from `o` to
`b`.
Unobserved changes of species are permitted, giving two speciation contributions. -/
noncomputable def ancestralBranchFactor (lam μ ψ ρ a b : ℝ) : ℝ :=
  Real.exp (∫ t in a..b, -(lam + μ + ψ) + 2 * lam * noSampleProbability lam μ ψ ρ t)

/-- The terminal-event factor: `μ` if the range ends in extinction (`0 < d`), otherwise `ρ`
if it has an extant sample and `1 - ρ` if it survives unsampled. -/
noncomputable def terminalFactor (μ ρ : ℝ) (r : StratigraphicRange) : ℝ :=
  if 0 < r.d then μ else if r.extantSample = true then ρ else 1 - ρ

/-- The oriented budding-process likelihood for parameters `lam`, `μ`, `ψ`, `ρ`, origin time
`x₀` and tree `T`, with `rᵢ = T.ranges i`:
`ψ ^ fossilCount T / (lam * (1 - noSampleProbability lam μ ψ ρ x₀)) *
  ∏ i, lam * terminalFactor μ ρ rᵢ * extendedRangeFactor lam μ ψ ρ dᵢ oᵢ *
    ancestralBranchFactor lam μ ψ ρ oᵢ bᵢ`,
assembled from its backward-equation transitions, terminal events and one `ψ` per fossil.
Dividing by `1 - noSampleProbability lam μ ψ ρ x₀` conditions on at least one sample.
The product's founding `lam` is cancelled because the origin is not a speciation event.
Fossil coordinates have their temporal ordering retained. -/
noncomputable def density {n : ℕ} (lam μ ψ ρ x₀ : ℝ) (T : ExtendedSampledTree n) : ℝ :=
  ψ ^ fossilCount T / (lam * (1 - noSampleProbability lam μ ψ ρ x₀)) *
    ∏ i, lam * terminalFactor μ ρ (T.ranges i) *
      extendedRangeFactor lam μ ψ ρ (T.ranges i).d (T.ranges i).o *
      ancestralBranchFactor lam μ ψ ρ (T.ranges i).o (T.ranges i).b

/-- The constant `c₁ = √((lam - μ - ψ) ^ 2 + 4 * lam * ψ)` in the closed-form
backward-equation solutions. -/
noncomputable def c₁ (lam μ ψ : ℝ) : ℝ :=
  Real.sqrt ((lam - μ - ψ) ^ 2 + 4 * lam * ψ)

/-- The constant `c₂ = -(lam - μ - 2 * lam * ρ - ψ) / c₁ lam μ ψ`, including the
extant-sampling boundary condition. -/
noncomputable def c₂ (lam μ ψ ρ : ℝ) : ℝ :=
  -(lam - μ - 2 * lam * ρ - ψ) / c₁ lam μ ψ

/-- Closed form of the no-sampled-descendant probability,
`1 + (-(lam - μ - ψ) + c₁ * (exp (-c₁ * t) * (1 - c₂) - (1 + c₂)) /
  (exp (-c₁ * t) * (1 - c₂) + (1 + c₂))) / (2 * lam)`,
where `c₁ = c₁ lam μ ψ` and `c₂ = c₂ lam μ ψ ρ`. -/
noncomputable def p (lam μ ψ ρ t : ℝ) : ℝ :=
  1 + (-(lam - μ - ψ) + c₁ lam μ ψ *
    ((Real.exp (-c₁ lam μ ψ * t) * (1 - c₂ lam μ ψ ρ) - (1 + c₂ lam μ ψ ρ)) /
      (Real.exp (-c₁ lam μ ψ * t) * (1 - c₂ lam μ ψ ρ) + (1 + c₂ lam μ ψ ρ)))) /
    (2 * lam)

/-- Closed-form transition function above a range's oldest sample,
`4 * exp (-c₁ * t) / (exp (-c₁ * t) * (1 - c₂) + (1 + c₂)) ^ 2`,
where `c₁ = c₁ lam μ ψ` and `c₂ = c₂ lam μ ψ ρ`. -/
noncomputable def q (lam μ ψ ρ t : ℝ) : ℝ :=
  4 * Real.exp (-c₁ lam μ ψ * t) /
    (Real.exp (-c₁ lam μ ψ * t) * (1 - c₂ lam μ ψ ρ) + (1 + c₂ lam μ ψ ρ)) ^ 2

/-- Closed-form transition function on an extended stratigraphic range,
`√(exp (-(lam + μ + ψ) * t) * q lam μ ψ ρ t)`. -/
noncomputable def qTilde (lam μ ψ ρ t : ℝ) : ℝ :=
  Real.sqrt (Real.exp (-(lam + μ + ψ) * t) * q lam μ ψ ρ t)

/-- The information used by the likelihood: range times and the three sample/event counts.
The number of ranges is fixed by `n`; the orientation and individual fossil coordinates may vary. -/
def SameSummary {n : ℕ} (T U : ExtendedSampledTree n) : Prop :=
  fossilCount T = fossilCount U ∧ extinctCount T = extinctCount U ∧
    extantCount T = extantCount U ∧
    ∀ i, (T.ranges i).b = (U.ranges i).b ∧ (T.ranges i).o = (U.ranges i).o ∧
      (T.ranges i).d = (U.ranges i).d

/-- Probability density of an oriented extended sampled tree under asymmetric (budding)
fossilized birth–death speciation, conditional on at least one sampled descendant.
For `0 < lam`, `0 ≤ μ`, `0 < ψ`, `0 < ρ ≤ 1` and an `Admissible` tree with `n` ranges,
`k = fossilCount T`, `m = extinctCount T` and `l = extantCount T`, the density is
`ψ^k μ^m ρ^l (1-ρ)^(n-m-l) / (lam(1-p(x₀)))` times the product of
`lam qTilde(oᵢ)/qTilde(dᵢ) q(bᵢ)/q(oᵢ)`. For complete sampling (`μ = 0`, `ρ = 1`),
it specializes to `ψ^k lam^(n-1) ∏ᵢ exp(-(lam+ψ)bᵢ)`. Two `Admissible` trees with the same
summary (`SameSummary`) have the same density, whatever their orientation and individual
fossil ages: they share `k`, `m`, `l` and every `bᵢ`, `oᵢ`, `dᵢ` on the same `n` ranges.

The likelihood is specified independently of these closed forms by the first-event recursion
and the two backward-equation transition integrals. `Admissible` makes explicit the source's
finite nonempty sampled-tree domain, nonnegative origin time, actual sample endpoints, rooted
orientation and support conditions: zero extinction rate allows no extinct species, and sampling
probability one samples every survivor. Thus `m + l ≤ n` and natural subtraction counts
unsampled survivors. No interpretation is asserted outside this domain.

Source: T. Stadler, A. Gavryushkina, R. C. M. Warnock, A. J. Drummond and T. A. Heath,
"The fossilized birth–death model for the analysis of stratigraphic range data under different
speciation modes", Journal of Theoretical Biology (2018), Sections 3.1–3.3, Theorems 1–2,
Equations (1)–(5), https://doi.org/10.1016/j.jtbi.2018.03.005. -/
public theorem_wanted density_eq {n : ℕ} (lam μ ψ ρ x₀ : ℝ) (T : ExtendedSampledTree n)
    (hlam : 0 < lam) (hμ : 0 ≤ μ) (hψ : 0 < ψ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hT : Admissible μ ρ x₀ T) :
    density lam μ ψ ρ x₀ T =
      (ψ ^ fossilCount T * μ ^ extinctCount T * ρ ^ extantCount T *
        (1 - ρ) ^ (n - extinctCount T - extantCount T)) /
        (lam * (1 - p lam μ ψ ρ x₀)) *
      (∏ i, lam * (qTilde lam μ ψ ρ (T.ranges i).o / qTilde lam μ ψ ρ (T.ranges i).d) *
        (q lam μ ψ ρ (T.ranges i).b / q lam μ ψ ρ (T.ranges i).o)) ∧
    (μ = 0 → ρ = 1 → density lam μ ψ ρ x₀ T =
      ψ ^ fossilCount T * lam ^ (n - 1) *
        ∏ i, Real.exp (-(lam + ψ) * (T.ranges i).b)) ∧
    (∀ U : ExtendedSampledTree n, Admissible μ ρ x₀ U → SameSummary T U →
      density lam μ ψ ρ x₀ T = density lam μ ψ ρ x₀ U)

end WantedExt.Biology.ExtendedSampledTreeDensityWanted
