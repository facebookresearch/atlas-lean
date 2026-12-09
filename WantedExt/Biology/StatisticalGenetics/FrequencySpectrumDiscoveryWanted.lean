/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.DetectionPower
public import Domains.Biology.StatisticalGenetics.GoodTuring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Expected frequency spectrum and discovery curve of a variant-frequency histogram

A class of variant sites has population frequencies described by a frequency histogram: a
finite set `X ⊂ (0, 1]` and, for each `x ∈ X`, a number `h x` of sites whose non-reference
allele has population frequency `x`. Sampling `k` alleles, a site of frequency `x` is seen in
`i` of them with probability `binomPmf k x i = C(k,i) x^i (1-x)^(k-i)`, independently across
sites. The sample site frequency spectrum `Fᵢ` (`spectrumCount`) counts the sites seen in
exactly `i` of the alleles; `expectSpectrum` is the expectation over the
product-of-Binomials law `siteSampleProb` on per-site count outcomes.

Recorded here (`expectedSpectrum_discoveryCurve`): the expected spectrum
`E[Fᵢ] = Σ_{x ∈ X} h(x) binomPmf k x i`; the discovery curve `D(N)` (`discovery`), the
expected number of distinct variants (`distinctCount`) in `N` alleles, with its increments
(also the expected singleton count per allele, as in the Good–Turing identity
`expect_missingMass` of `Domains.Biology.StatisticalGenetics.GoodTuring`), monotonicity,
concavity and limit; and the limit of identifiability through the histogram moments `mⱼ`
(`histMoment`): each `E[Fᵢ]` for `i ≤ k` involves only `m₁, …, mₖ`, while `D(N)` involves
moments up to order `N`, so two histograms with the same first `k` moments share their
expected spectrum in a cohort of `k` alleles yet may have different discovery curves
beyond `k`.

Source: J. Zou, G. Valiant, P. Valiant, K. Karczewski, S. O. Chan, K. Samocha, M. Lek,
S. Sunyaev, M. Daly and D. G. MacArthur, "Quantifying unobserved protein-coding variants
in human populations provides a roadmap for large-scale sequencing projects", Nature
Communications 7 (2016), 13293, https://doi.org/10.1038/ncomms13293, Methods, "UnseenEst
algorithm". The source states the expected-spectrum and discovery-curve formulas; it does
not prove the monotonicity, concavity, increment, singleton and limit clauses of item 2,
or item 3.
-/

open Finset
open MathlibExt.Biology.CancerGenomics.DetectionPower

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.FrequencySpectrumDiscoveryWanted

/-- The variant sites of a frequency histogram: for each frequency `x ∈ X`, `h x` sites. -/
def VariantSite (X : Finset ℝ) (h : ℝ → ℕ) : Type := Σ x : {x // x ∈ X}, Fin (h x.1)

noncomputable instance (X : Finset ℝ) (h : ℝ → ℕ) : Fintype (VariantSite X h) :=
  inferInstanceAs (Fintype (Σ x : {x // x ∈ X}, Fin (h x.1)))

noncomputable instance (X : Finset ℝ) (h : ℝ → ℕ) : DecidableEq (VariantSite X h) :=
  inferInstanceAs (DecidableEq (Σ x : {x // x ∈ X}, Fin (h x.1)))

/-- Population frequency of a variant site. -/
def siteFreq (X : Finset ℝ) (h : ℝ → ℕ) (s : VariantSite X h) : ℝ := (s.1).1

/-- Probability weight of a per-site count outcome `c` in a sample of `k` alleles: the product
over sites of the Binomial laws, sites sampled independently. -/
noncomputable def siteSampleProb (X : Finset ℝ) (h : ℝ → ℕ) (k : ℕ)
    (c : VariantSite X h → Fin (k + 1)) : ℝ :=
  ∏ s, binomPmf k (siteFreq X h s) (c s)

/-- `Fᵢ`: the number of sites observed in exactly `i` of the `k` alleles. -/
noncomputable def spectrumCount (X : Finset ℝ) (h : ℝ → ℕ) {k : ℕ}
    (c : VariantSite X h → Fin (k + 1)) (i : ℕ) : ℕ :=
  #{s | (c s).val = i}

/-- The number of distinct variants observed: the sites seen in at least one allele. -/
noncomputable def distinctCount (X : Finset ℝ) (h : ℝ → ℕ) {k : ℕ}
    (c : VariantSite X h → Fin (k + 1)) : ℕ :=
  #{s | (c s).val ≠ 0}

/-- Expectation over per-site count outcomes in a sample of `k` alleles. -/
noncomputable def expectSpectrum (X : Finset ℝ) (h : ℝ → ℕ) (k : ℕ)
    (f : (VariantSite X h → Fin (k + 1)) → ℝ) : ℝ :=
  ∑ c, siteSampleProb X h k c * f c

/-- Discovery curve: the expected number of distinct variants in `N` alleles, in closed form. -/
noncomputable def discovery (X : Finset ℝ) (h : ℝ → ℕ) (N : ℕ) : ℝ :=
  ∑ x ∈ X, (h x : ℝ) * (1 - (1 - x) ^ N)

/-- `mⱼ`: the `j`-th moment of the frequency histogram. -/
noncomputable def histMoment (X : Finset ℝ) (h : ℝ → ℕ) (j : ℕ) : ℝ :=
  ∑ x ∈ X, (h x : ℝ) * x ^ j

/-- **Expected frequency spectrum and discovery curve of a variant-frequency histogram**
(Zou et al. 2016, Methods, "UnseenEst algorithm"). Let `X ⊂ (0, 1]` be finite and `h x`
the number of variant sites of population frequency `x`, supported on `X`. Sample `k`
alleles, each site independently Binomial (`siteSampleProb`), and let `Fᵢ`
(`spectrumCount`) be the number of sites seen in exactly `i` alleles.

1. **Expected spectrum.** `E[Fᵢ] = Σ_{x ∈ X} h(x) binomPmf k x i` for `1 ≤ i ≤ k`.
2. **Discovery curve.** The expected number of distinct variants (`distinctCount`) in `N`
   alleles is `D(N) = Σ_{x ∈ X} h(x) (1 - (1-x)^N)` (`discovery`); `D` is nondecreasing
   and concave (antitone increments) in `N`, with increments
   `D(N+1) - D(N) = Σ_x h(x) x (1-x)^N = E[F₁⁽ᴺ⁺¹⁾] / (N+1)`, and `D(N) → Σ_x h(x)`.
3. **Limit of identifiability.** Each `E[Fᵢ]`, `i ≤ k`, depends on `h` only through the
   moments `mⱼ = Σ_x h(x) x^j` (`histMoment`) for `1 ≤ j ≤ k`, whereas
   `D(N) = Σ_{j=1}^N (-1)^{j+1} C(N,j) mⱼ` involves moments up to order `N`. Two
   histograms with the same first `k` moments produce the same expected spectrum in a
   cohort of `k` alleles but can have different discovery curves for `N > k`.

Source: Zou et al. (2016), https://doi.org/10.1038/ncomms13293. The source states the two
formulas; it does not prove the monotonicity, concavity, increment, singleton and limit
clauses of item 2, or item 3. -/
public theorem_wanted expectedSpectrum_discoveryCurve (X : Finset ℝ) (h : ℝ → ℕ)
    (hX : ∀ x ∈ X, 0 < x ∧ x ≤ 1)
    (hsupp : ∀ x ∉ X, h x = 0) :
    -- 1. Expected spectrum.
    (∀ (k i : ℕ), 1 ≤ i → i ≤ k →
      expectSpectrum X h k (fun c => (spectrumCount X h c i : ℝ)) =
        ∑ x ∈ X, (h x : ℝ) * binomPmf k x i) ∧
    -- 2. Discovery curve: expectation equals the closed form.
    (∀ N : ℕ, expectSpectrum X h N (fun c => (distinctCount X h c : ℝ)) =
        discovery X h N) ∧
    -- 2. Discovery increments: closed form and singleton identity.
    (∀ N : ℕ, discovery X h (N + 1) - discovery X h N =
        ∑ x ∈ X, (h x : ℝ) * x * (1 - x) ^ N ∧
      discovery X h (N + 1) - discovery X h N =
        expectSpectrum X h (N + 1) (fun c => (spectrumCount X h c 1 : ℝ)) / (N + 1)) ∧
    -- 2. The discovery curve is nondecreasing and concave.
    (Monotone (discovery X h) ∧
      Antitone (fun N => discovery X h (N + 1) - discovery X h N)) ∧
    -- 2. The discovery curve tends to the total number of sites.
    Filter.Tendsto (discovery X h) Filter.atTop (nhds (∑ x ∈ X, (h x : ℝ))) ∧
    -- 3. The expected spectrum depends on `h` only through the first `k` moments.
    (∀ (k i : ℕ), 1 ≤ i → i ≤ k →
      expectSpectrum X h k (fun c => (spectrumCount X h c i : ℝ)) =
        (k.choose i : ℝ) * ∑ t ∈ Finset.range (k - i + 1),
          ((k - i).choose t : ℝ) * (-1) ^ t * histMoment X h (i + t)) ∧
    -- 3. The discovery curve involves moments up to order `N`.
    (∀ N : ℕ, discovery X h N =
        ∑ j ∈ Finset.Icc 1 N, (-1) ^ (j + 1) * (N.choose j : ℝ) * histMoment X h j) ∧
    -- 3. Same first `k` moments give the same expected spectrum.
    (∀ (X₁ X₂ : Finset ℝ) (h₁ h₂ : ℝ → ℕ),
      (∀ x ∈ X₁, 0 < x ∧ x ≤ 1) → (∀ x ∉ X₁, h₁ x = 0) →
      (∀ x ∈ X₂, 0 < x ∧ x ≤ 1) → (∀ x ∉ X₂, h₂ x = 0) →
      ∀ k : ℕ, (∀ j ∈ Finset.Icc 1 k, histMoment X₁ h₁ j = histMoment X₂ h₂ j) →
        ∀ i : ℕ, 1 ≤ i → i ≤ k →
          expectSpectrum X₁ h₁ k (fun c => (spectrumCount X₁ h₁ c i : ℝ)) =
          expectSpectrum X₂ h₂ k (fun c => (spectrumCount X₂ h₂ c i : ℝ))) ∧
    -- 3. ... but discovery curves beyond `k` can differ.
    ∀ k : ℕ, ∃ (X₁ X₂ : Finset ℝ) (h₁ h₂ : ℝ → ℕ),
      (∀ x ∈ X₁, 0 < x ∧ x ≤ 1) ∧ (∀ x ∉ X₁, h₁ x = 0) ∧
      (∀ x ∈ X₂, 0 < x ∧ x ≤ 1) ∧ (∀ x ∉ X₂, h₂ x = 0) ∧
      (∀ j ∈ Finset.Icc 1 k, histMoment X₁ h₁ j = histMoment X₂ h₂ j) ∧
      ∃ N : ℕ, k < N ∧ discovery X₁ h₁ N ≠ discovery X₂ h₂ N

end WantedExt.Biology.StatisticalGenetics.FrequencySpectrumDiscoveryWanted
