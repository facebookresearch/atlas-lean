/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.CountUnionBound
public import MathlibExt.Probability.Combinatorics.RootedExtensions
public import MathlibExt.Probability.Distributions.PoissonBinomialChernoff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Upper-tail scans over occurring cores

The local Poisson-binomial tail is exact. Calibrating it at each *occurring* site costs the
expected number of occurring sites in the union bound `measureReal_exists_le_expectedCount_mul`,
without independence between sites. That bound takes the least count that can pass each site's
test; in particular it does not charge once per count as well as once per site. Sites are
indexed positions: use one order per vertex set to count unlabeled positions, or count the
supplied ordered positions instead.

E. Birmelé, *Detecting local network motifs*, Electron. J. Statist. 6 (2012), 908–933,
https://doi.org/10.1214/12-EJS698, Sections 2–3. The exponential-moment bound
`poissonBinomialTail_le_exp_neg_rate` does not provide the additional large-deviation
prefactor. That refinement needs a different estimate.
-/

@[expose] public section

namespace ProbabilityTheory.RootedExtension

open Finset MeasureTheory Real
open MathlibExt.Probability.Combinatorics.SecondMomentMethod
  (expectedCount measureReal_exists_le_expectedCount_mul)
open ProbabilityTheory.PoissonBinomial (rate)
open scoped BigOperators

/-- Switching point for the prefactor, for `l > 0`. -/
noncomputable def switchPoint (l : ℝ) : ℝ :=
  1 + (1 + sqrt (1 + 16 * π * l)) / (4 * π * l)

/-- The multiplicative refinement is one through the switch (inclusive). Its other branch is
used only above that switch, hence has positive denominator for positive mean. -/
noncomputable def prefactor (l t : ℝ) : ℝ :=
  if t ≤ switchPoint l then 1 else sqrt (t + 1) / (sqrt (2 * π * l) * (t - 1))

/-- Negative logarithm of the refined upper bound, used only for `l > 0` and `t > 0`. -/
noncomputable def score (l t : ℝ) : ℝ := rate l t - log (prefactor l t)

/-- Relative excess of an integer count; probability statements about it require `0 < l`. -/
noncomputable def excess (l : ℝ) (n : ℕ) : ℝ := (n - l) / l

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {k m : ℕ}

/-- At any observed site with the specified raw block law, the probability of an occurring
exact core *and* at least `n` extensions is its occurrence probability times the exact tail.
`Z` may, in particular, be the observation `readSite u` of a whole random directed graph. -/
theorem measureReal_fst_eq_and_le_extensionCount_eq_mul_poissonBinomialTail
    {μ : Measure Ω} (Z : Ω → Core k × (Fin m → Profile k))
    (ν : Measure (Core k))
    [IsProbabilityMeasure ν] (ρ : Fin m → Measure (Profile k)) [∀ j, IsProbabilityMeasure (ρ j)]
    (hZ : HasLaw Z (ν.prod (Measure.pi ρ)) μ) (c : Core k) (B : Finset (Profile k)) (n : ℕ) :
    μ.real {ω | (Z ω).1 = c ∧ n ≤ extensionCount B (Z ω).2} =
      μ.real {ω | (Z ω).1 = c} * poissonBinomialTail (fun j => (ρ j).real (B : Set _)) n := by
  have block (E : Set (Fin m → Profile k)) :
      μ.real {ω | (Z ω).1 = c ∧ (Z ω).2 ∈ E} = ν.real {c} * (Measure.pi ρ).real E := by
    let D : Set (Core k × (Fin m → Profile k)) := {z | z.1 = c ∧ z.2 ∈ E}
    have hd : MeasurableSet D := .of_discrete
    have h := measureReal_prod_fst_eq_and_snd_mem ρ ν c E
    change (ν.prod (Measure.pi ρ)).real D = _ at h
    change μ.real (Z ⁻¹' D) = _
    rw [← h, ← hZ.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply₀ hZ.aemeasurable hd.nullMeasurableSet]
  have hc : μ.real {ω | (Z ω).1 = c} = ν.real {c} := by simpa using block Set.univ
  calc _ = ν.real {c} * (Measure.pi ρ).real {x | n ≤ extensionCount B x} :=
          block {x | n ≤ extensionCount B x}
    _ = _ := by rw [hc, measureReal_le_extensionCount_eq_poissonBinomialTail]

omit [IsProbabilityMeasure μ] in
/-- The real relative-excess event on a positive-mean exact core uses the *ceiling* of the
real count threshold, including at equality. With `l = ∑ⱼ ρⱼ(B) > 0`, the probability that the
core is `c` and `t ≤ excess l N` equals the core probability times the exact tail at
`⌈(1 + t) l⌉₊`. This is a joint probability; dividing both sides by the core probability is
valid only when that probability is positive. -/
theorem measureReal_fst_eq_and_le_excess_eq_mul_poissonBinomialTail_ceil
    (Z : Ω → Core k × (Fin m → Profile k)) (ν : Measure (Core k))
    [IsProbabilityMeasure ν] (ρ : Fin m → Measure (Profile k)) [∀ j, IsProbabilityMeasure (ρ j)]
    (hZ : HasLaw Z (ν.prod (Measure.pi ρ)) μ) (c : Core k) (B : Finset (Profile k)) (t : ℝ)
    (hl : 0 < ∑ j, (ρ j).real (B : Set _)) :
    μ.real {ω | (Z ω).1 = c ∧
        t ≤ excess (∑ j, (ρ j).real (B : Set _)) (extensionCount B (Z ω).2)} =
      μ.real {ω | (Z ω).1 = c} * poissonBinomialTail (fun j => (ρ j).real (B : Set _))
        ⌈(1 + t) * ∑ j, (ρ j).real (B : Set _)⌉₊ := by
  have hiff (n : ℕ) : t ≤ excess (∑ j, (ρ j).real (B : Set _)) n ↔
      ⌈(1 + t) * ∑ j, (ρ j).real (B : Set _)⌉₊ ≤ n := by
    rw [excess, le_div_iff₀ hl, Nat.ceil_le]
    constructor <;> intro h <;> linarith
  simp_rw [hiff]
  exact measureReal_fst_eq_and_le_extensionCount_eq_mul_poissonBinomialTail Z ν ρ hZ c B _

/-- **Exact local-tail scan.** The event is that at least one occurring core has an extension
count whose exact Poisson-binomial tail is at most `a`. Its probability is at most `a` times
`expectedCount μ A = ∑ᵢ P(A i)`, the expected number of occurring cores, where
`A i = {ω | (Z i ω).1 = c i}`. The hypotheses describe raw observations, not fitted p-values or
tail inequalities. The accepted profiles and the candidate laws can differ from site to site. -/
theorem measureReal_exists_poissonBinomialTail_le_le_expectedCount_mul
    (Z : ι → Ω → Core k × (Fin m → Profile k))
    (ν : ι → Measure (Core k)) [∀ i, IsProbabilityMeasure (ν i)]
    (ρ : ι → Fin m → Measure (Profile k)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (hZ : ∀ i, HasLaw (Z i) ((ν i).prod (Measure.pi (ρ i))) μ)
    (c : ι → Core k) (B : ι → Finset (Profile k)) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | ∃ i, (Z i ω).1 = c i ∧ poissonBinomialTail
      (fun j => (ρ i j).real (B i : Set _)) (extensionCount (B i) (Z i ω).2) ≤ a} ≤
      expectedCount μ (fun i => {ω | (Z i ω).1 = c i}) * a := by
  let A (i : ι) : Set Ω := {ω | (Z i ω).1 = c i}
  let N (i : ι) (ω : Ω) : ℕ := extensionCount (B i) (Z i ω).2
  let tail (i : ι) (n : ℕ) : ℝ := poissonBinomialTail (fun j => (ρ i j).real (B i : Set _)) n
  have hj (i : ι) (n : ℕ) : μ.real (A i ∩ {ω | n ≤ N i ω}) = μ.real (A i) * tail i n :=
    measureReal_fst_eq_and_le_extensionCount_eq_mul_poissonBinomialTail (Z i) (ν i) (ρ i)
      (hZ i) (c i) (B i) n
  change μ.real {ω | ∃ i, ω ∈ A i ∧ tail i (N i ω) ≤ a} ≤ expectedCount μ A * a
  refine measureReal_exists_le_expectedCount_mul A N (fun i n => tail i n ≤ a) ha ?_
  intro i n hn
  exact (hj i n).le.trans (mul_le_mul_of_nonneg_left hn measureReal_nonneg)

/-- **Positive-excess score exceedance.** `ScoreAtLeast l s n` holds when `0 < l`,
`0 < excess l n` and `s ≤ score l (excess l n)`. Zero-mean sites and counts not strictly
exceeding their mean do not satisfy it, regardless of Lean's values for division and logarithm
off domain. -/
def ScoreAtLeast (l s : ℝ) (n : ℕ) : Prop :=
  0 < l ∧ 0 < excess l n ∧ s ≤ score l (excess l n)

private theorem prefactor_pos {l t : ℝ} (hl : 0 < l) (ht : 0 < t) : 0 < prefactor l t := by
  unfold prefactor
  split_ifs with h
  · exact zero_lt_one
  · have h1 : 1 < switchPoint l := by
      unfold switchPoint
      have : 0 < (1 + sqrt (1 + 16 * π * l)) / (4 * π * l) := by positivity
      linarith
    have h2 : 0 < t - 1 := sub_pos.mpr (h1.trans (lt_of_not_ge h))
    positivity

/-- **From a scalar large-tail estimate to a global graph score.** At each position `u i`,
fix an exact core state `c i`; test all outside vertices against the *pointed* pattern `(H,q)`,
so that site `i` accepts the profiles `rootedProfiles (c i) H q`. The statement writes out
the mean `l i = ∑ⱼ (ρ i j).real (rootedProfiles (c i) H q)` of accepted outside vertices.
The event is existence of an occurring site whose count satisfies `ScoreAtLeast` at score `s`
(the finite maximum event, false when no site qualifies). Its probability is at most
`expectedCount μ A * exp (-s)`, where `A i = {ω | (readSite (u i) (G ω)).1 = c i}`. The
hypotheses about the graph are laws of raw edge blocks, not independence of the resulting tests
across positions.

Only the scalar large-excess inequality `hlarge` is a premise: it is a finite numerical check on
the attainable counts `n ≤ m` at each site with positive mean and relative excess above
`switchPoint`. The Chernoff branch, the exact-core probability and the union factor do not need
that estimate. One may refine each position into its compatible exact core states: they are
disjoint there and their weights add, without mixing their Bernoulli laws. -/
theorem measureReal_exists_scoreAtLeast_le_expectedCount_mul_exp_neg {V : Type*}
    (G : Ω → V → V → Bool) (u : ι → (Fin k ⊕ Fin m) ≃ V) (c : ι → Core k) (H : Core k)
    (q : Profile k) (ν : ι → Measure (Core k)) [∀ i, IsProbabilityMeasure (ν i)]
    (ρ : ι → Fin m → Measure (Profile k)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (hG : ∀ i, HasLaw (fun ω => readSite (u i) (G ω)) ((ν i).prod (Measure.pi (ρ i))) μ)
    (s : ℝ)
    (hlarge : ∀ i (n : ℕ), n ≤ m →
      0 < ∑ j, (ρ i j).real (rootedProfiles (c i) H q : Set _) →
      switchPoint (∑ j, (ρ i j).real (rootedProfiles (c i) H q : Set _)) <
        excess (∑ j, (ρ i j).real (rootedProfiles (c i) H q : Set _)) n →
      poissonBinomialTail (fun j => (ρ i j).real (rootedProfiles (c i) H q : Set _)) n ≤
        prefactor (∑ j, (ρ i j).real (rootedProfiles (c i) H q : Set _))
            (excess (∑ j, (ρ i j).real (rootedProfiles (c i) H q : Set _)) n) *
          exp (-rate (∑ j, (ρ i j).real (rootedProfiles (c i) H q : Set _))
            (excess (∑ j, (ρ i j).real (rootedProfiles (c i) H q : Set _)) n))) :
    μ.real {ω | ∃ i, (readSite (u i) (G ω)).1 = c i ∧
        ScoreAtLeast (∑ j, (ρ i j).real (rootedProfiles (c i) H q : Set _)) s
          (extensionCount (rootedProfiles (c i) H q) (readSite (u i) (G ω)).2)} ≤
      expectedCount μ (fun i => {ω | (readSite (u i) (G ω)).1 = c i}) * exp (-s) := by
  let Z := fun i ω => readSite (u i) (G ω)
  let B := fun i => rootedProfiles (c i) H q
  let p := fun i j => (ρ i j).real (B i : Set _)
  let l := fun i => ∑ j, p i j
  refine (measureReal_mono ?_).trans
    (measureReal_exists_poissonBinomialTail_le_le_expectedCount_mul Z ν ρ hG c B
      (exp_pos (-s)).le)
  rintro ω ⟨i, hc, hl, hd, hscore⟩
  refine ⟨i, hc, ?_⟩
  let n := extensionCount (B i) (Z i ω).2
  let d := excess (l i) n
  change poissonBinomialTail (p i) n ≤ exp (-s)
  change 0 < l i at hl
  change 0 < d at hd
  change s ≤ score (l i) d at hscore
  have hn : n ≤ m := by
    calc n ≤ ∑ _j : Fin m, 1 := sum_le_sum fun j _ => by
             change (if _ then 1 else 0 : ℕ) ≤ 1
             split <;> decide
      _ = m := by simp
  have hcut : (1 + d) * l i = n := by
    dsimp only [d, excess]
    field_simp [hl.ne']
    ring
  have htail : poissonBinomialTail (p i) n ≤ prefactor (l i) d * exp (-rate (l i) d) := by
    by_cases h : d ≤ switchPoint (l i)
    · rw [prefactor, ite_eq_left h, one_mul]
      exact poissonBinomialTail_le_exp_neg_rate (p i)
        (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩) hd.le n hcut.le
    · exact hlarge i n hn hl (lt_of_not_ge h)
  calc _ ≤ _ := htail
    _ = exp (log (prefactor (l i) d) + -rate (l i) d) := by
          rw [exp_add, exp_log (prefactor_pos hl hd)]
    _ = exp (-score (l i) d) := by unfold score; congr 1; ring
    _ ≤ _ := exp_le_exp.mpr (neg_le_neg hscore)

end ProbabilityTheory.RootedExtension
