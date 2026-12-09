/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.PhredQuality
public import MathlibExt.Probability.Distributions.PoissonBinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace WantedExt.Biology.VariantBasesNullWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.ComputationalBiology.PhredQuality
open Domains.Biology.StatisticalGenetics.ReadMixtureContamination
open scoped NNReal BigOperators

/-- Masses computed by adding one trial at a time at the front of the vector: the empty
vector has mass `1` at `0` and `0` elsewhere; for `p : Fin (N + 1) → ℝ`, the mass at `0` is
`1 - p 0` times the mass of `Fin.tail p` at `0`, and the mass at `j + 1` is `p 0` times the
mass of `Fin.tail p` at `j` plus `1 - p 0` times its mass at `j + 1`. The recursion is defined
for every real `p`; its values are probabilities only when each `p i` lies in `[0, 1]`. -/
noncomputable def callerMass : {N : ℕ} → (Fin N → ℝ) → ℕ → ℝ
  | 0, _, j => if j = 0 then 1 else 0
  | _ + 1, p, 0 => (1 - p 0) * callerMass (Fin.tail p) 0
  | _ + 1, p, j + 1 =>
      p 0 * callerMass (Fin.tail p) j + (1 - p 0) * callerMass (Fin.tail p) (j + 1)

/-- The sum of the recursively computed masses `callerMass p j` over `K ≤ j ≤ N`, the upper
tail at the count `K`. -/
noncomputable def callerPValue {N : ℕ} (p : Fin N → ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc K N, callerMass p j

/-- A variant is called when `callerPValue p K` is strictly below the Bonferroni threshold
`0.05 / tests`. The number of tests is positive in the null-model statement. -/
def callsVariant {N : ℕ} (p : Fin N → ℝ) (K tests : ℕ) : Prop :=
  callerPValue p K < (0.05 : ℝ) / (tests : ℝ)

/-- Quality after the variant-base policy with threshold `T` (default `20`, that is Q20): a
variant base (`variant = true`) with quality `Q < T` is discarded (`none`), a variant base with
`T ≤ Q` receives quality `T`, and a reference base keeps its quality `Q`. -/
noncomputable def adjustedQuality (Q : ℝ≥0) (variant : Bool) (T : ℝ≥0 := 20) :
    Option ℝ≥0 :=
  if variant then if Q < T then none else some T else some Q

/-- **Poisson-binomial null for variant bases from base qualities.** On a probability space,
in a column of `N` base calls, the sequencing-error indicators `E` are measurable and mutually
independent, with Bernoulli probabilities `pᵢ = 10^(-Qᵢ/10)` for nonnegative real Phred
qualities `Qᵢ`; each `pᵢ` lies in `(0, 1]` and has Phred score `Qᵢ`. Under the no-true-variant
null, the non-reference indicators `b` are measurable and agree almost everywhere with `E`.
Their count has the Poisson-binomial mass function, computed by the first-step
recurrence and its zero case, initialized with unit mass at zero for the empty column.
At the observed count from `ω₀`, the computed upper tail is the sum of all masses at or
above that count and the null probability of at least that many errors. For a positive
number `M` of tests, the caller calls a variant precisely when this value is strictly below
the Bonferroni threshold `0.05 / M`, at the source's significance level `0.05`.

The caller discards variant calls with quality below `T`, assigns quality `T` to retained
variants, and preserves reference-call qualities. Its default is Q20. The final clause
computes the tail after this policy, representing a discarded trial by probability zero
and counting only retained variants, and applies the same Bonferroni threshold `0.05 / M`.
This is a calculation on the observed column; no independence of indicators after
data-dependent filtering is assumed.

Source: A. Wilm et al., "LoFreq: a sequence-quality aware, ultra-sensitive variant caller
for uncovering cell-population heterogeneity from high-throughput sequencing datasets",
Nucleic Acids Research 40 (2012), 11189–11201, Materials and Methods, "Modeling sequencing
error", Equation (1), and "Sequencing quality", https://doi.org/10.1093/nar/gks918. -/
public theorem_wanted variant_bases_poisson_binomial_null
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (Q : Fin N → ℝ≥0) (E b : Fin N → Ω → Bool) (ω₀ : Ω)
    (hBernoulli : ∀ i,
      IsBernoulliRV (fun ω => if E i ω then 1 else 0) μ (phredErrorProb (Q i)))
    (hIndep : iIndepFun E μ) (hMeas : ∀ i, Measurable (E i))
    (hCallsMeas : ∀ i, Measurable (b i))
    (hNull : ∀ i, b i =ᵐ[μ] E i)
    (M : ℕ) (hTests : 0 < M) :
    let p : Fin N → ℝ := fun i => phredErrorProb (Q i)
    let X : Fin N → Ω → ℕ := fun i ω => if b i ω then 1 else 0
    let K := ∑ i, X i ω₀
    (∀ i, p i = (10 : ℝ) ^ (-(Q i : ℝ) / 10) ∧
      p i ∈ Set.Ioc 0 1 ∧ phredScore (p i) = (Q i : ℝ)) ∧
    (∀ j : ℕ, μ.real {ω | ∑ i, X i ω = j} = poissonBinomialPMF p j ∧
      callerMass p j = poissonBinomialPMF p j) ∧
    (∀ (m : ℕ) (a : ℝ) (q : Fin m → ℝ),
      poissonBinomialPMF (Fin.cons a q) 0 = (1 - a) * poissonBinomialPMF q 0 ∧
      ∀ j : ℕ, poissonBinomialPMF (Fin.cons a q) (j + 1) =
        a * poissonBinomialPMF q j + (1 - a) * poissonBinomialPMF q (j + 1)) ∧
    (∀ j : ℕ, poissonBinomialPMF (Fin.elim0 : Fin 0 → ℝ) j =
      if j = 0 then 1 else 0) ∧
    (callerPValue p K = poissonBinomialTail p K ∧
      poissonBinomialTail p K = (∑' j : ℕ, if K ≤ j then poissonBinomialPMF p j else 0) ∧
      poissonBinomialTail p K = μ.real {ω | K ≤ ∑ i, X i ω} ∧
      poissonBinomialTail p K =
        μ.real {ω | K ≤ ∑ i, if E i ω then (1 : ℕ) else 0} ∧
      (callsVariant p K M ↔
        μ.real {ω | K ≤ ∑ i, X i ω} < (0.05 : ℝ) / (M : ℝ))) ∧
    (∀ i, adjustedQuality (Q i) (b i ω₀) =
      adjustedQuality (Q i) (b i ω₀) 20) ∧
    (∀ T : ℝ≥0,
      (∀ i, adjustedQuality (Q i) (b i ω₀) T = none ↔ b i ω₀ = true ∧ Q i < T) ∧
      (∀ i, b i ω₀ = true → T ≤ Q i →
        adjustedQuality (Q i) (b i ω₀) T = some T) ∧
      (∀ i, b i ω₀ = false → adjustedQuality (Q i) (b i ω₀) T = some (Q i)) ∧
      (let pT : Fin N → ℝ := fun i =>
          (adjustedQuality (Q i) (b i ω₀) T).elim 0 phredErrorProb
       let KT : ℕ := ∑ i, if b i ω₀ = true ∧ T ≤ Q i then 1 else 0
       callerPValue pT KT = poissonBinomialTail pT KT ∧
         (callsVariant pT KT M ↔
           poissonBinomialTail pT KT < (0.05 : ℝ) / (M : ℝ))))

end WantedExt.Biology.VariantBasesNullWanted
