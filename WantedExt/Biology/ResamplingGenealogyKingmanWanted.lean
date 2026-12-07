/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.Kingman
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Basic.Real.ENatENNReal

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal

noncomputable section

namespace WantedExt.Biology.ResamplingGenealogyKingmanWanted

open MathlibExt.Biology.PopulationGenetics.Coalescent

/-- Partitions of the labeled sample. -/
abbrev SamplePartition (n : ℕ) := Finpartition (univ : Finset (Fin n))

/-- Offspring counts read from a parental index vector. -/
def offspring {N : ℕ} (a : Fin N → Fin N) (i : Fin N) : ℕ :=
  #{j | a j = i}

/-- The pair-merger probability `c_N`; step `r` represents source generation `r + 1`. -/
def pairMergerProb {N : ℕ} (a : Fin N → Fin N) : ℝ :=
  (∑ i, ((offspring a i).descFactorial 2 : ℝ)) / (N.descFactorial 2 : ℝ)

/-- The multiple-merger bound `D_N` of Koskela et al. (2020), Section 2. -/
def multipleMergerBound {N : ℕ} (a : Fin N → Fin N) : ℝ :=
  (∑ i, ((offspring a i).descFactorial 2 : ℝ) *
    ((offspring a i : ℝ) + (∑ j ∈ univ.erase i, (offspring a j : ℝ) ^ 2) / N)) /
      ((N : ℝ) * (N.descFactorial 2 : ℝ))

/-- The ancestor `m` generations backwards from generation zero. -/
def ancestor {N : ℕ} (A : ℕ → Fin N → Fin N) : ℕ → Fin N → Fin N
  | 0 => id
  | m + 1 => A m ∘ ancestor A m

open scoped Classical in
/-- The partition by common ancestors of the first `n` particles.
For `N < n` the value is singletons, a convention invisible to the limit. -/
def genealogy {N : ℕ} (n : ℕ) (A : ℕ → Fin N → Fin N) (m : ℕ) : SamplePartition n :=
  if h : n ≤ N then
    Finpartition.ofSetoid (Setoid.ker fun i : Fin n => ancestor A m (Fin.castLE h i))
  else ⊥

/-- The least `s ≥ 1` with cumulative pair-merger probability at least `t`;
an unreachable threshold has value `⊤`. In particular `τ_N(0) = 1`. -/
def timeChange {N : ℕ} (A : ℕ → Fin N → Fin N) (t : ℝ) : ℕ∞ :=
  hittingAfter (fun s (B : ℕ → Fin N → Fin N) => ∑ r ∈ range s, pairMergerProb (B r))
    (Set.Ici t) 1 A

/-- Steps `u ≤ r < v` are source generations `u + 1, …, v`.
Extended nonnegative sums also cover infinite clock values. -/
def windowSum (f : ℕ → ℝ≥0∞) (u v : ℕ∞) : ℝ≥0∞ :=
  ∑' r : ℕ, if u ≤ r ∧ (r : ℕ∞) < v then f r else 0

/-- Given offspring counts of all generations, parental index vectors are independent
and uniform among vectors realizing their respective counts. The finite-event conditional
probabilities specify both uniformity and conditional independence. -/
def RandomAssignment {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → ℕ → Fin N → Fin N) : Prop :=
  ∀ (s : Finset ℕ) (b : ℕ → Fin N → Fin N),
    μ[{ω | ∀ r ∈ s, A ω r = b r}.indicator fun _ => (1 : ℝ) |
      MeasurableSpace.comap (fun ω r => offspring (A ω r)) inferInstance] =ᵐ[μ]
    fun ω => ∏ r ∈ s,
      if offspring (A ω r) = offspring (b r) then
        ((#{a : Fin N → Fin N | offspring a = offspring (b r)} : ℕ) : ℝ)⁻¹
      else 0

/-- A single binary merger: refinement with exactly one fewer block. -/
def IsMerge {n : ℕ} (π ρ : SamplePartition n) : Prop :=
  π ≤ ρ ∧ π.parts.card = ρ.parts.card + 1

/-- Complete binary-merger histories from singletons, with one final repeated state.
Uniform choice among these histories chooses a uniform pair of blocks at each jump:
the number of choices at each level depends only on its block count. -/
def IsKingmanHistory (n : ℕ) (H : Fin (n + 1) → SamplePartition n) : Prop :=
  H 0 = ⊥ ∧ ∀ j : Fin n,
    if j.val + 1 < n then IsMerge (H j.castSucc) (H j.succ)
    else H j.castSucc = H j.succ

/-- The partition at time `t` along a merger history, using the prerequisite's independent
holding times `T n, T (n - 1), …, T 2`. -/
def kingmanState (n : ℕ) (H : Fin (n + 1) → SamplePartition n)
    (ω : Icc 2 n → ℝ) (t : ℝ) : SamplePartition n :=
  H ⟨#{j ∈ range (n - 1) | (∑ k ∈ Icc (n - j) n, (KingmanTimes.ofPi n).T k ω) ≤ t}, by
    have h := card_le_card (filter_subset
      (fun j => (∑ k ∈ Icc (n - j) n, (KingmanTimes.ofPi n).T k ω) ≤ t)
      (range (n - 1)))
    rw [card_range] at h
    omega⟩

open scoped Classical in
/-- The joint probabilities of Kingman's labeled `n`-coalescent: independent exponential
holding times from `KingmanTimes.ofPi`, independent of the uniform binary-merger history.
The same history and holding times are used at every observation time. -/
def kingmanFDD (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (x : Fin m → SamplePartition n) : ℝ :=
  (∑ H : Fin (n + 1) → SamplePartition n,
    if IsKingmanHistory n H then
      (piMeasure n).real {ω | ∀ i, kingmanState n H ω (t i) = x i}
    else 0) /
    ((#{H : Fin (n + 1) → SamplePartition n | IsKingmanHistory n H} : ℕ) : ℝ)

/-- **Kingman limit of genealogies of weighted resampling particle systems.**
For infinitely many backwards generations, `A N ω r j` is the parent in generation `r + 1`
of child `j` in generation `r`; offspring counts are consequently defined by `offspring`.
Assume measurable parental vectors and random assignment conditional on the offspring counts
of every generation together. If, for every `0 ≤ s < t`, the expected accumulated `D_N` and
`c_N²` over generations `τ_N(s) + 1, …, τ_N(t)` vanish, the expected pair-merger probability
at each fixed generation vanishes, and `E[τ_N(t) - τ_N(s)] ≤ C_{t,s} N`, then the time-changed
sample genealogy converges to Kingman's `n`-coalescent in finite-dimensional distributions.

The linear bound is imposed for the source's population sizes `N ≥ 2`; the sample condition
`n ≤ N` holds eventually for every fixed `n`. Nonnegative expectations use lower Lebesgue
integrals, preventing infinite expectations from being treated as zero. Clock differences
are in `ℕ∞`; the bound at `s = 0` implies finite clocks almost surely. The value `toNat ⊤ = 0`
therefore does not affect the limit. The minimum starts at generation one, including at
`t = 0`; the fixed-generation condition controls this initial step. The spaces may vary
with `N`. The measurability assumption is the standard random-variable background condition.

Source: J. Koskela, P. A. Jenkins, A. M. Johansen and D. Spanò, *Asymptotic genealogies of
interacting particle systems with an application to sequential Monte Carlo*, Ann. Statist.
48(1) (2020), 560–583, Section 2, Lemma 1 and Theorem 1,
https://doi.org/10.1214/19-AOS1823; erratum, Ann. Statist. 50(4) (2022), 2467–2468,
https://doi.org/10.1214/21-AOS2135 (preprint arXiv:1804.01811v7, pp. 4–9).
Conditioning on all generations is the assumption required by the proof's first display;
see Koskela et al., *Genealogical processes of non-neutral population models under rapid
mutation*, arXiv:2406.16465v3, Section 1, and S. Rubenthaler, *Counterexample to a transition
probability formula for the ancestral process*, arXiv:2305.03560, Theorem 3.1 and Corollary 3.2.
Per-generation conditional uniformity alone does not suffice. -/
theorem_wanted tendsto_fdd_genealogy_timeChange
    (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (μ : (N : ℕ) → Measure (Ω N))
    [∀ N, IsProbabilityMeasure (μ N)] (A : (N : ℕ) → Ω N → ℕ → Fin N → Fin N)
    (hA : ∀ N, Measurable (A N)) (hRA : ∀ N, RandomAssignment (μ N) (A N))
    (hD : ∀ s t : ℝ, 0 ≤ s → s < t → Tendsto (fun N => ∫⁻ ω,
      windowSum (fun r => ENNReal.ofReal (multipleMergerBound (A N ω r)))
        (timeChange (A N ω) s) (timeChange (A N ω) t) ∂μ N) atTop (𝓝 0))
    (hc : ∀ r : ℕ, Tendsto (fun N => ∫⁻ ω,
      ENNReal.ofReal (pairMergerProb (A N ω r)) ∂μ N) atTop (𝓝 0))
    (hc2 : ∀ s t : ℝ, 0 ≤ s → s < t → Tendsto (fun N => ∫⁻ ω,
      windowSum (fun r => ENNReal.ofReal (pairMergerProb (A N ω r) ^ 2))
        (timeChange (A N ω) s) (timeChange (A N ω) t) ∂μ N) atTop (𝓝 0))
    (hτ : ∀ s t : ℝ, 0 ≤ s → s < t → ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      ∫⁻ ω, ((timeChange (A N ω) t - timeChange (A N ω) s : ℕ∞) : ℝ≥0∞) ∂μ N ≤
        ENNReal.ofReal (C * N))
    (n : ℕ) {k : ℕ} (t : Fin (k + 1) → ℝ) (ht0 : 0 ≤ t 0) (ht : Monotone t)
    (x : Fin (k + 1) → SamplePartition n) :
    Tendsto (fun N => (μ N).real
      {ω | ∀ i, genealogy n (A N ω) (timeChange (A N ω) (t i)).toNat = x i})
      atTop (𝓝 (kingmanFDD n t x))

end WantedExt.Biology.ResamplingGenealogyKingmanWanted
