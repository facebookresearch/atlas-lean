/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# Adaptive Monte Carlo recovery of full-MC Benjamini–Hochberg discoveries

Finite sample pools, the adaptive procedure, and its wanted correctness and FDR guarantee.
-/

@[expose] public section

namespace WantedExt.Biology.AdaptiveMonteCarloMultipleTestingWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting

abbrev SamplePool (m n : ℕ) := Fin m → Fin n → Bool

abbrev RevealOrder (m n : ℕ) := Fin m → Equiv.Perm (Fin n)

instance (m n : ℕ) : MeasurableSpace (RevealOrder m n) := ⊤

/-- Independent uniform permutations reveal each hypothesis's finite pool without replacement. -/
noncomputable def revealLaw (m n : ℕ) : Measure (RevealOrder m n) := uniformOn Set.univ

/-- The add-one full-Monte-Carlo permutation p-value. -/
noncomputable def fullMonteCarloPValue {m n : ℕ} (B : SamplePool m n) (i : Fin m) : ℝ :=
  (1 + ∑ j : Fin n, if B i j then (1 : ℝ) else 0) / (n + 1 : ℕ)

/-- Cumulative samples after batches `1, …, l`: round each `γ^j` upward and cap at `n`.
In particular the first nominal batch is `⌈γ⌉`. -/
noncomputable def sampleCount (γ : ℝ) (n l : ℕ) : ℕ :=
  min n (∑ j ∈ Finset.range l, Nat.ceil (γ ^ (j + 1)))

/-- Number of positive indicators in a revealed prefix of a pool. -/
def observedCount {m n : ℕ} (B : SamplePool m n) (σ : RevealOrder m n)
    (i : Fin m) (s : ℕ) : ℕ :=
  ∑ j : Fin n, if j.val < s ∧ B i (σ i j) = true then 1 else 0

/-- Bounds are functions only of the hypothesis, batch index, and revealed positive count. -/
abbrev ConfidenceBounds (m : ℕ) := Fin m → ℕ → ℕ → ℝ × ℝ

/-- Initial bounds are `[0,1]`; at exhaustion, both endpoints are the exact add-one p-value. -/
noncomputable def interval {m n : ℕ} (γ : ℝ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) (i : Fin m) (l : ℕ) : ℝ × ℝ :=
  let s := sampleCount γ n l
  let k := observedCount B σ i s
  if s = n then
    let p := (1 + (k : ℝ)) / (n + 1 : ℕ)
    (p, p)
  else if l = 0 then (0, 1) else bounds i l k

structure AMTState (m : ℕ) where
  stage : Fin m → ℕ
  rank : ℕ

noncomputable def stateBounds {m n : ℕ} (γ : ℝ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) (st : AMTState m) : Fin m → ℝ × ℝ :=
  fun i => interval γ bounds B σ i (st.stage i)

noncomputable def uncertain {m : ℕ} (α : ℝ) (c : Fin m → ℝ × ℝ)
    (r : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => (c i).1 ≤ α * r / m ∧ α * r / m < (c i).2

/-- Descending rank update: `numBelow` is `m - |{i : lower_i > α*r/m}|`.
At most `m` strict decreases are possible. -/
noncomputable def lowerRank {m : ℕ} (α : ℝ) (lb : Fin m → ℝ) (r : ℕ) : ℕ :=
  (fun k => min k (numBelow lb (α * k / m)))^[m + 1] r

noncomputable def amtStep {m n : ℕ} (α γ : ℝ) (L : ℕ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) (st : AMTState m) : AMTState m := by
  classical
  let U := uncertain α (stateBounds γ bounds B σ st) st.rank
  exact if U = ∅ then st else
    let stages := fun i => if i ∈ U then min L (st.stage i + 1) else st.stage i
    let lb := fun i => (interval γ bounds B σ i (stages i)).1
    ⟨stages, lowerRank α lb st.rank⟩

/-- Start at rank `m`. Each active step increases at least one of the `m` counters,
each bounded by `L`; the extra step accommodates the terminal check. -/
noncomputable def amtFinalState {m n : ℕ} (α γ : ℝ) (L : ℕ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) : AMTState m :=
  (amtStep α γ L bounds B σ)^[m * L + 1] ⟨fun _ => 0, m⟩

noncomputable def amtRejections {m n : ℕ} (α γ : ℝ) (L : ℕ) (bounds : ConfidenceBounds m)
    (B : SamplePool m n) (σ : RevealOrder m n) : Finset (Fin m) :=
  let st := amtFinalState α γ L bounds B σ
  let c := stateBounds γ bounds B σ st
  Finset.univ.filter fun i => (c i).2 ≤ α * st.rank / m

/-- BH's existing FDR theorem applied to the full-Monte-Carlo p-values. -/
theorem fullMonteCarlo_bh_fdr_le {m n : ℕ} (ν : Measure (SamplePool m n))
    [IsProbabilityMeasure ν] (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hp : ∀ i, Measurable fun B : SamplePool m n => fullMonteCarloPValue B i)
    (hindep : iIndepFun (fun i B => fullMonteCarloPValue B i) ν)
    (H0 : Finset (Fin m))
    (hnull : ∀ i ∈ H0, IsValidPValue ν (fun B => fullMonteCarloPValue B i)) :
    ∫ B, falseDiscoveryProportion H0 (bhRejections α (fullMonteCarloPValue B)) ∂ν ≤
      α * H0.card / m :=
  integral_falseDiscoveryProportion_bhRejections_le_of_isValidPValue ν
    (fun i B => fullMonteCarloPValue B i) hp hindep H0 hnull α hα₀ hα₁

/-- **Adaptive Monte Carlo multiple testing recovers the full-MC BH discoveries.**
For `m,n > 0`, nominal level `α ∈ [0,1]`, and any `δ > 0`, AMT reveals uniformly permuted
finite Boolean pools in geometric batches `1, …, L`, with upward integer rounding and
truncation at `n`. The logarithmic batch budget exhausts a pool. Each one-sided confidence
error, for every fixed pool, hypothesis and batch, is at most `δ/(2mL)`. Bounds use only the
revealed positive count, lie in `[0,1]`, start at `[0,1]`, and become exact at exhaustion.

The algorithm terminates with the descending-rank fixed point and no uncertain hypotheses.
For every fixed pool it returns exactly `bhRejections α` of the add-one full-MC p-values
with probability at least `1-δ`. Thus recovery also holds for every random-pool law,
unconditionally and conditionally on every full-MC p-value vector of positive probability.
The fixed-pool clause covers every realized pool, including those of zero probability under
that law. No Bernoulli assumption is needed for recovery: every finite Boolean pool is covered.
For the FDR refinement, measurable, independent full-MC p-values and super-uniform true-null
p-values give FDR at most `α * |H0| / m + δ`. These are the BH assumptions; within-hypothesis
conditional Bernoulli sampling alone does not assert independence across hypotheses.

Source: M. J. Zhang, J. Zou and D. Tse, "Adaptive Monte Carlo Multiple Testing via
Multi-Armed Bandits", PMLR 97 (ICML 2019), 7512–7522, Section 2, Algorithm 1, Theorems 1–3,
Proposition 1 and Remarks 1–2, https://proceedings.mlr.press/v97/zhang19t.html;
https://doi.org/10.48550/arXiv.1902.00197. -/
public theorem_wanted amt_recovers_fullMonteCarlo_bh (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (α γ δ : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ : 1 < γ) (hδ : 0 < δ)
    (L : ℕ) (hL : 0 < L)
    (hlog : L ≤ Nat.ceil (Real.log (n + 1 : ℕ) / Real.log γ) + 1)
    (hfull : sampleCount γ n L = n) (bounds : ConfidenceBounds m)
    (hordered : ∀ i l k, l ≤ L → k ≤ sampleCount γ n l →
      0 ≤ (bounds i l k).1 ∧ (bounds i l k).1 ≤ (bounds i l k).2 ∧
        (bounds i l k).2 ≤ 1)
    (hlower : ∀ (B : SamplePool m n) (i : Fin m) (l : ℕ), 1 ≤ l → l ≤ L →
      (revealLaw m n).real {σ | fullMonteCarloPValue B i < (interval γ bounds B σ i l).1}
        ≤ δ / (2 * m * L))
    (hupper : ∀ (B : SamplePool m n) (i : Fin m) (l : ℕ), 1 ≤ l → l ≤ L →
      (revealLaw m n).real {σ | (interval γ bounds B σ i l).2 < fullMonteCarloPValue B i}
        ≤ δ / (2 * m * L)) :
    (∀ (B : SamplePool m n) (σ : RevealOrder m n),
      let st := amtFinalState α γ L bounds B σ
      let c := stateBounds γ bounds B σ st
      uncertain α c st.rank = ∅ ∧ st.rank = numBelow (fun i => (c i).1) (α * st.rank / m)) ∧
    (∀ B : SamplePool m n,
      1 - δ ≤ (revealLaw m n).real
        {σ | amtRejections α γ L bounds B σ = bhRejections α (fullMonteCarloPValue B)}) ∧
    (∀ (ν : Measure (SamplePool m n)), IsProbabilityMeasure ν →
      1 - δ ≤ (ν.prod (revealLaw m n)).real
        {x | amtRejections α γ L bounds x.1 x.2 =
          bhRejections α (fullMonteCarloPValue x.1)}) ∧
    (∀ (ν : Measure (SamplePool m n)), IsProbabilityMeasure ν →
      ∀ p : Fin m → ℝ,
      ν {B | fullMonteCarloPValue B = p} ≠ 0 →
      1 - δ ≤ ((ν.prod (revealLaw m n))[|{x | fullMonteCarloPValue x.1 = p}]).real
        {x | amtRejections α γ L bounds x.1 x.2 = bhRejections α p}) ∧
    (∀ (ν : Measure (SamplePool m n)), IsProbabilityMeasure ν →
      (∀ i, Measurable fun B : SamplePool m n => fullMonteCarloPValue B i) →
      iIndepFun (fun i B => fullMonteCarloPValue B i) ν →
      ∀ H0 : Finset (Fin m),
      (∀ i ∈ H0, IsValidPValue ν (fun B => fullMonteCarloPValue B i)) →
      ∫ x, falseDiscoveryProportion H0 (amtRejections α γ L bounds x.1 x.2)
          ∂(ν.prod (revealLaw m n)) ≤ α * H0.card / m + δ)

end WantedExt.Biology.AdaptiveMonteCarloMultipleTestingWanted
