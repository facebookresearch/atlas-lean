/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RootedExtensions
public import MathlibExt.Probability.Combinatorics.SecondMomentMethod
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
expected number of occurring sites in the union bound, without independence between sites.
The proof takes the least count that can pass each site's test; in particular it does not
charge once per count as well as once per site. Sites are indexed positions: use one order
per vertex set to count unlabeled positions, or count the supplied ordered positions instead.

E. Birmelé, *Detecting local network motifs*, Electron. J. Statist. 6 (2012), 908–933,
https://doi.org/10.1214/12-EJS698, Sections 2–3. The exponential-moment bound below does not
provide the additional large-deviation prefactor. That refinement needs a different estimate.
-/

@[expose] public section

namespace ProbabilityTheory.RootedExtension

open Finset MeasureTheory Real
open MathlibExt.Probability.Combinatorics.SecondMomentMethod (count)
open scoped BigOperators

/-- Poisson Chernoff exponent at relative excess `t`, used for positive mean `l` and `t > 0`. -/
noncomputable def rate (l t : ℝ) : ℝ := l * ((1 + t) * log (1 + t) - t)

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

private lemma tailZero {m : ℕ} (p : Fin m → ℝ) : poissonBinomialTail p 0 = 1 := by
  rw [poissonBinomialTail, ← sum_poissonBinomialPMF p, Nat.range_succ_eq_Icc_zero]

private lemma tiltedTail {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    poissonBinomialTail p n ≤ exp ((∑ i, p i) * (exp s - 1) - s * n) := by
  have hpos : 0 ≤ exp s - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr hs)
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [tailZero]
    | succ n =>
      rw [poissonBinomialTail, Finset.Icc_eq_empty (by omega : ¬ n + 1 ≤ 0), sum_empty]
      exact (exp_pos _).le
  | succ m ih =>
    cases n with
    | zero =>
      rw [tailZero, Nat.cast_zero, mul_zero, sub_zero, one_le_exp_iff]
      exact mul_nonneg (sum_nonneg fun i _ => (hp i).1) hpos
    | succ n =>
      let q := Fin.tail p
      let a := p 0
      let b := (∑ i, q i) * (exp s - 1) - s * (n + 1 : ℕ)
      have ha : a ∈ Set.Icc (0 : ℝ) 1 := hp 0
      have hq (i : Fin m) : q i ∈ Set.Icc (0 : ℝ) 1 := hp i.succ
      have hn := ih q hq n
      have hn' := ih q hq (n + 1)
      have hrec : poissonBinomialTail p (n + 1) = a * poissonBinomialTail q n +
          (1 - a) * poissonBinomialTail q (n + 1) := by
        conv_lhs => rw [← Fin.cons_self_tail p, poissonBinomialTail_cons_succ]
        change poissonBinomialTail q (n + 1) + a * poissonBinomialPMF q n = _
        rw [poissonBinomialTail_eq_add q n]
        ring
      have he : (∑ i, q i) * (exp s - 1) - s * n = s + b := by
        dsimp [b]; push_cast; ring
      rw [he, exp_add] at hn
      change poissonBinomialTail q (n + 1) ≤ exp b at hn'
      rw [hrec]
      calc _ ≤ a * (exp s * exp b) + (1 - a) * exp b :=
              add_le_add (mul_le_mul_of_nonneg_left hn ha.1)
                (mul_le_mul_of_nonneg_left hn' (sub_nonneg.mpr ha.2))
        _ = (a * (exp s - 1) + 1) * exp b := by ring
        _ ≤ exp (a * (exp s - 1)) * exp b :=
              mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
        _ = _ := by
              rw [← exp_add, Fin.sum_univ_succ p]
              congr 1
              change a * (exp s - 1) + ((∑ i, q i) * (exp s - 1) - _) =
                (a + ∑ i, q i) * (exp s - 1) - _
              ring

/-- **Chernoff bound without a prefactor.** At any integer cutoff `n ≥ (1+t)∑pᵢ`, the exact
Poisson-binomial upper tail is at most `exp (-rate (∑pᵢ) t)`. The proof tilts by `log (1+t)`;
it uses neither a Poisson approximation nor an asymptotic regime. -/
theorem chernoffTail {m : ℕ} (p : Fin m → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (hn : (1 + t) * (∑ i, p i) ≤ n) :
    poissonBinomialTail p n ≤ exp (-rate (∑ i, p i) t) := by
  have hs : 0 ≤ log (1 + t) := log_nonneg (by linarith)
  refine (tiltedTail p hp _ hs n).trans (exp_le_exp.mpr ?_)
  rw [exp_log (by linarith : (0 : ℝ) < 1 + t)]
  calc _ ≤ (∑ i, p i) * (1 + t - 1) - log (1 + t) * ((1 + t) * ∑ i, p i) :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left hn hs) _
    _ = _ := by unfold rate; ring

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A finite family of occurring positions, with a possibly different integer test at each one.
Bounds on the *upper tail at each passing count* imply a single family bound, weighted by the
actual expectation of the occurrence count. Neither monotonicity of the test nor independence
between sites is needed. -/
theorem scan_le_expected (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (N : ι → Ω → ℕ)
    (pass : ι → ℕ → Prop) {a : ℝ} (ha : 0 ≤ a)
    (ht : ∀ i n, pass i n → μ.real (A i ∩ {ω | n ≤ N i ω}) ≤ μ.real (A i) * a) :
    μ.real {ω | ∃ i, ω ∈ A i ∧ pass i (N i ω)} ≤ (∫ ω, count A ω ∂μ) * a := by
  classical
  let E (i : ι) := A i ∩ {ω | pass i (N i ω)}
  have hE (i : ι) : μ.real (E i) ≤ μ.real (A i) * a := by
    by_cases h : ∃ n, pass i n
    · have hsub : E i ⊆ A i ∩ {ω | Nat.find h ≤ N i ω} :=
        fun _ hω => ⟨hω.1, Nat.find_min' h hω.2⟩
      exact (measureReal_mono hsub).trans (ht i _ (Nat.find_spec h))
    · have hempty : E i = ∅ := Set.Subset.antisymm
          (fun ω hω => (h ⟨N i ω, hω.2⟩).elim) (Set.empty_subset _)
      rw [hempty, measureReal_empty]
      exact mul_nonneg measureReal_nonneg ha
  have hu : {ω | ∃ i, ω ∈ A i ∧ pass i (N i ω)} = ⋃ i ∈ (univ : Finset ι), E i := by
    ext ω; simp [E]
  have he : (∫ ω, count A ω ∂μ) = ∑ i, μ.real (A i) := by
    unfold count
    rw [integral_finsetSum]
    · exact sum_congr rfl fun i _ => integral_indicator_one (hA i)
    · exact fun i _ => (integrable_const (1 : ℝ)).indicator (hA i)
  rw [hu, he, sum_mul]
  exact (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun i _ => hE i)

variable {k m : ℕ}

/-- At any observed site with the specified raw block law, the probability of an occurring
exact core *and* at least `n` extensions is its occurrence probability times the exact tail.
`Z` may, in particular, be the observation `readSite u` of a whole random directed graph. -/
theorem observedJointTail {μ : Measure Ω} [IsProbabilityMeasure μ] {k m : ℕ}
    (Z : Ω → Core k × (Fin m → Profile k)) (ν : Measure (Core k))
    [IsProbabilityMeasure ν] (ρ : Fin m → Measure (Profile k)) [∀ j, IsProbabilityMeasure (ρ j)]
    (hZ : HasLaw Z (ν.prod (Measure.pi ρ)) μ) (c : Core k) (B : Finset (Profile k)) (n : ℕ) :
    μ.real {ω | (Z ω).1 = c ∧ n ≤ extensionCount B (Z ω).2} =
      μ.real {ω | (Z ω).1 = c} * poissonBinomialTail (fun j => (ρ j).real (B : Set _)) n := by
  have block (E : Set (Fin m → Profile k)) :
      μ.real {ω | (Z ω).1 = c ∧ (Z ω).2 ∈ E} = ν.real {c} * (Measure.pi ρ).real E := by
    let D : Set (Core k × (Fin m → Profile k)) := {z | z.1 = c ∧ z.2 ∈ E}
    have hd : MeasurableSet D := .of_discrete
    have h := coreJoint ρ ν c E
    change (ν.prod (Measure.pi ρ)).real D = _ at h
    change μ.real (Z ⁻¹' D) = _
    rw [← h, ← hZ.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply₀ hZ.aemeasurable hd.nullMeasurableSet]
  have hc : μ.real {ω | (Z ω).1 = c} = ν.real {c} := by simpa using block Set.univ
  calc _ = ν.real {c} * (Measure.pi ρ).real {x | n ≤ extensionCount B x} :=
          block {x | n ≤ extensionCount B x}
    _ = _ := by rw [hc, countTail]

/-- The real relative-excess event on a positive-mean exact core uses the *ceiling* of the
real count threshold, including at equality. This is a joint probability; dividing both
sides by the core probability is valid only when that probability is positive. -/
theorem observedExcessTail (Z : Ω → Core k × (Fin m → Profile k)) (ν : Measure (Core k))
    [IsProbabilityMeasure ν] (ρ : Fin m → Measure (Profile k)) [∀ j, IsProbabilityMeasure (ρ j)]
    (hZ : HasLaw Z (ν.prod (Measure.pi ρ)) μ) (c : Core k) (B : Finset (Profile k)) (t : ℝ) :
    let p := fun j => (ρ j).real (B : Set _)
    let l := ∑ j, p j
    0 < l → μ.real {ω | (Z ω).1 = c ∧ t ≤ excess l (extensionCount B (Z ω).2)} =
      μ.real {ω | (Z ω).1 = c} * poissonBinomialTail p ⌈(1 + t) * l⌉₊ := by
  let l := ∑ j, (ρ j).real (B : Set _)
  dsimp only
  intro hl
  have hiff (n : ℕ) : t ≤ excess l n ↔ ⌈(1 + t) * l⌉₊ ≤ n := by
    rw [excess, le_div_iff₀ hl, Nat.ceil_le]
    constructor <;> intro h <;> linarith
  change μ.real {ω | (Z ω).1 = c ∧ t ≤ excess l (extensionCount B (Z ω).2)} = _
  simp_rw [hiff]
  exact observedJointTail Z ν ρ hZ c B _

/-- **Exact local-tail scan.** The event is that at least one occurring core has an extension
count whose exact Poisson-binomial tail is at most `a`. Its probability is at most `a` times
the expected number of cores. The hypotheses describe raw observations, not fitted p-values or
tail inequalities. The accepted profiles and the candidate laws can differ from site to site. -/
theorem exactScan (Z : ι → Ω → Core k × (Fin m → Profile k)) (hm : ∀ i, Measurable (Z i))
    (ν : ι → Measure (Core k)) [∀ i, IsProbabilityMeasure (ν i)]
    (ρ : ι → Fin m → Measure (Profile k)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (hZ : ∀ i, HasLaw (Z i) ((ν i).prod (Measure.pi (ρ i))) μ)
    (c : ι → Core k) (B : ι → Finset (Profile k)) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | ∃ i, (Z i ω).1 = c i ∧ poissonBinomialTail
      (fun j => (ρ i j).real (B i : Set _)) (extensionCount (B i) (Z i ω).2) ≤ a} ≤
      (∫ ω, count (fun i => {z | (Z i z).1 = c i}) ω ∂μ) * a := by
  let A (i : ι) : Set Ω := {ω | (Z i ω).1 = c i}
  let N (i : ι) (ω : Ω) : ℕ := extensionCount (B i) (Z i ω).2
  let tail (i : ι) (n : ℕ) : ℝ := poissonBinomialTail (fun j => (ρ i j).real (B i : Set _)) n
  have hA (i : ι) : MeasurableSet (A i) :=
    (hm i).fst (measurableSet_singleton (c i))
  have hj (i : ι) (n : ℕ) : μ.real (A i ∩ {ω | n ≤ N i ω}) = μ.real (A i) * tail i n :=
    observedJointTail (μ := μ) (Z i) (ν i) (ρ i) (hZ i) (c i) (B i) n
  change μ.real {ω | ∃ i, ω ∈ A i ∧ tail i (N i ω) ≤ a} ≤ (∫ ω, count A ω ∂μ) * a
  refine scan_le_expected (μ := μ) A hA N (fun i n => tail i n ≤ a) (a := a) ha ?_
  intro i n hn
  exact (hj i n).le.trans (mul_le_mul_of_nonneg_left hn measureReal_nonneg)

/-- A positive-excess score exceedance. Zero-mean sites and counts not strictly exceeding their
mean do not contribute, regardless of Lean's values for division and logarithm off domain. -/
def scoreAtLeast (l s : ℝ) (n : ℕ) : Prop :=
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
fix an exact core state `c i`; test all outside vertices against the *pointed* pattern `(H,q)`.
The event is existence of an occurring site with positive relative excess and score at least
`s` (the finite maximum event, false when no site qualifies). The hypotheses about the graph
are laws of raw edge blocks, not independence of the resulting tests across positions.

Only the scalar large-excess inequality is a premise: it is a finite numerical check on the
attainable counts at each site. The Chernoff branch, the exact-core probability and the union
factor do not need that estimate. One may refine each position into its compatible exact core
states: they are disjoint there and their weights add, without mixing their Bernoulli laws. -/
theorem graphScoreScan_of_largeTail {V : Type*} (G : Ω → V → V → Bool)
    (u : ι → (Fin k ⊕ Fin m) ≃ V) (c : ι → Core k) (H : Core k) (q : Profile k)
    (ν : ι → Measure (Core k)) [∀ i, IsProbabilityMeasure (ν i)]
    (ρ : ι → Fin m → Measure (Profile k)) [∀ i j, IsProbabilityMeasure (ρ i j)]
    (hm : ∀ i, Measurable (fun ω => readSite (u i) (G ω)))
    (hG : ∀ i, HasLaw (fun ω => readSite (u i) (G ω)) ((ν i).prod (Measure.pi (ρ i))) μ)
    (s : ℝ) (_hs : 0 < s) :
    let Z := fun i ω => readSite (u i) (G ω)
    let B := fun i => rootedProfiles (c i) H q
    let p := fun i j => (ρ i j).real (B i : Set _)
    let l := fun i => ∑ j, p i j
    (∀ i (n : ℕ), n ≤ m → 0 < l i → switchPoint (l i) < excess (l i) n →
      poissonBinomialTail (p i) n ≤ prefactor (l i) (excess (l i) n) *
        exp (-rate (l i) (excess (l i) n))) →
    μ.real {ω | ∃ i, (Z i ω).1 = c i ∧ scoreAtLeast (l i) s (extensionCount (B i) (Z i ω).2)} ≤
      (∫ ω, count (fun i => {z | (Z i z).1 = c i}) ω ∂μ) * exp (-s) := by
  let Z := fun i ω => readSite (u i) (G ω)
  let B := fun i => rootedProfiles (c i) H q
  let p := fun i j => (ρ i j).real (B i : Set _)
  let l := fun i => ∑ j, p i j
  dsimp only
  intro hlarge
  refine (measureReal_mono ?_).trans (exactScan Z hm ν ρ hG c B (exp_pos (-s)).le)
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
      exact chernoffTail (p i) (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩) hd.le n hcut.le
    · exact hlarge i n hn hl (lt_of_not_ge h)
  calc _ ≤ _ := htail
    _ = exp (log (prefactor (l i) d) + -rate (l i) d) := by
          rw [exp_add, exp_log (prefactor_pos hl hd)]
    _ = exp (-score (l i) d) := by unfold score; congr 1; ring
    _ ≤ _ := exp_le_exp.mpr (neg_le_neg hscore)

end ProbabilityTheory.RootedExtension
