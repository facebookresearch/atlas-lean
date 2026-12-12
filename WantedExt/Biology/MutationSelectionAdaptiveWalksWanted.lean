/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Mutation, selection and adaptive walks

Formal target statements for six theorems on the balance of mutation and selection:

1. **Kingman's house-of-cards equilibrium (1978):** the fixed points of the measure-valued
   house-of-cards recursion, with condensation of an atom of mass `1 - u / u_c` at the maximal
   fitness when `u < u_c`.
2. **Orr's snowball theorem (1995):** the exact number of untested allelic combinations between
   two diverging lineages, and the binomial law with mean `p K (K - 1) / 2` of the number of
   pairwise Dobzhansky–Muller incompatibilities.
3. **Gillespie–Orr extreme-value theory (1984, 2002):** exponential spacings of the top
   fitnesses in the Gumbel domain and Orr's distribution-free transition probabilities.
4. **Gillespie's within-generation variance penalty (1974):** the `O(1 / N)` drift correction
   that favours the allele with the smaller offspring-number variance.
5. **Gillespie's overdispersed molecular clock (1984):** the asymptotic index of dispersion
   of an episodic (compound renewal) substitution process.
6. **Kondrashov's deterministic mutation hypothesis (1988):** the asexual load `e^(-U)` and
   the large-threshold advantage of sex under truncation selection.

Sources:
- J. F. C. Kingman, *A simple model for the balance between selection and mutation*,
  J. Appl. Probab. 15 (1978), 1–12.
- R. Bürger, *The Mathematical Theory of Selection, Recombination, and Mutation*, Wiley, 2000,
  Chapter IV.
- H. A. Orr, *The population genetics of speciation: the evolution of hybrid
  incompatibilities*, Genetics 139 (1995), 1805–1813.
- J. H. Gillespie, *Molecular evolution over the mutational landscape*, Evolution 38 (1984),
  1116–1129.
- H. A. Orr, *The population genetics of adaptation: the adaptation of DNA sequences*,
  Evolution 56 (2002), 1317–1330.
- J. H. Gillespie, *Natural selection for within-generation variance in offspring number*,
  Genetics 76 (1974), 601–606.
- J. H. Gillespie, *The molecular clock may be an episodic clock*, Proc. Natl. Acad. Sci. USA
  81 (1984), 8009–8013.
- M. Kimura and T. Maruyama, *The mutational load with epistatic gene interactions in
  fitness*, Genetics 54 (1966), 1337–1351.
- A. S. Kondrashov, *Deleterious mutations and the evolution of sexual reproduction*, Nature
  336 (1988), 435–440.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace WantedExt.Biology.MutationSelectionAdaptiveWalksWanted

/-! ## Kingman's house-of-cards model -/

/-- One generation of Kingman's house-of-cards recursion with mutation probability `u` and
mutant fitness distribution `q`:
`p'(dx) = (1 - u) x p(dx) / ∫ y p(dy) + u q(dx)` (Kingman 1978). -/
noncomputable def houseOfCardsStep (u : ℝ) (q p : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 - u) / ∫ y, y ∂p) • p.withDensity (fun x => ENNReal.ofReal x) +
    ENNReal.ofReal u • q

/-- Kingman's critical integral `∫ q(dx) / (1 - x)` in `ℝ≥0∞`. The inverse is taken in
`ℝ≥0∞`, so an atom of `q` at `1` makes the integral `∞`. The critical mutation probability is
`u_c = (kingmanCriticalIntegral q)⁻¹`. -/
noncomputable def kingmanCriticalIntegral (q : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (ENNReal.ofReal (1 - x))⁻¹ ∂q

/-- **Kingman's house-of-cards equilibrium and condensation theorem** (Kingman 1978; Bürger
2000, Chapter IV). Let `0 < u < 1`, and let `q` be a probability measure on `[0, 1]` whose
essential supremum is `1`, i.e. `q (1 - ε, ∞) > 0` for every `ε > 0`. Call a probability
measure `p` on `[0, 1]` an equilibrium if `houseOfCardsStep u q p = p`, and write
`I = kingmanCriticalIntegral q`, so that `u ≥ u_c` iff `1 ≤ u I`. Then:

1. there is exactly one equilibrium, and its mean fitness `w̄ = ∫ x p(dx)` satisfies
   `1 - u ≤ w̄`;
2. if `1 ≤ u I`, the equilibrium is absolutely continuous with respect to `q`, with density
   `u w̄ / (w̄ - (1 - u) x)`, and `w̄` solves `∫ u w̄ / (w̄ - (1 - u) x) q(dx) = 1`;
3. if `u I < 1`, the equilibrium condenses: `w̄ = 1 - u` and
   `p = u q(dx) / (1 - x) + (1 - u I) δ₁`, so `p` has an atom of mass `1 - u / u_c > 0` at
   the maximal fitness `1` and is not absolutely continuous with respect to `q`. -/
theorem_wanted kingman_house_of_cards_equilibrium
    (u : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) (q : Measure ℝ) [IsProbabilityMeasure q]
    (hq : q (Set.Icc 0 1)ᶜ = 0) (hsup : ∀ ε : ℝ, 0 < ε → 0 < q (Set.Ioi (1 - ε))) :
    let I := kingmanCriticalIntegral q
    let IsEq : Measure ℝ → Prop := fun p =>
      IsProbabilityMeasure p ∧ p (Set.Icc 0 1)ᶜ = 0 ∧ houseOfCardsStep u q p = p
    (∃! p : Measure ℝ, IsEq p) ∧
    (∀ p, IsEq p → 1 - u ≤ ∫ x, x ∂p) ∧
    (1 ≤ ENNReal.ofReal u * I → ∀ p, IsEq p →
      p = q.withDensity (fun x =>
        ENNReal.ofReal (u * (∫ y, y ∂p) / ((∫ y, y ∂p) - (1 - u) * x))) ∧
      ∫ x, u * (∫ y, y ∂p) / ((∫ y, y ∂p) - (1 - u) * x) ∂q = 1) ∧
    (ENNReal.ofReal u * I < 1 → ∀ p, IsEq p →
      ∫ x, x ∂p = 1 - u ∧
      p = q.withDensity (fun x => ENNReal.ofReal (u / (1 - x))) +
        (1 - ENNReal.ofReal u * I) • Measure.dirac (1 : ℝ) ∧
      p {1} = 1 - ENNReal.ofReal u * I ∧ 0 < p {1} ∧ ¬ p ≪ q)

/-! ## Orr's snowball theorem -/

/-- The untested `m`-locus allelic combinations of Orr's two-lineage model. The substitutions
`0, …, K - 1` occur in this order, substitution `i` in lineage `ℓ i`, so after `t`
substitutions the genome of lineage `c` carries the derived allele exactly at the loci `i`
with `i < t` and `ℓ i = c`. A combination is a pair `(S, D)` of a set `S` of `m` loci and the
subset `D ⊆ S` carrying derived alleles (ancestral alleles on `S \ D`); it is untested if no
genome of either lineage at any time `t ≤ K` carries exactly the derived alleles `D` on `S`.
Every such combination occurs in the `F₁` hybrid. -/
def untestedCombinations {K : ℕ} (ℓ : Fin K → Bool) (m : ℕ) :
    Finset (Finset (Fin K) × Finset (Fin K)) :=
  Finset.univ.filter fun SD =>
    SD.1.card = m ∧ SD.2 ⊆ SD.1 ∧
      ∀ c : Bool, ∀ t : Fin (K + 1),
        SD.2 ≠ SD.1.filter fun (i : Fin K) => i.1 < t.1 ∧ ℓ i = c

/-- **Orr's snowball theorem for Dobzhansky–Muller incompatibilities** (Orr 1995). Two
lineages diverge from a common ancestor by `K` substitutions at distinct loci, made in the
order `0, …, K - 1`, substitution `i` in lineage `ℓ i`; `k₁` and `k₂` count the substitutions
of the two lineages. Then:

1. for every `m`, the number of untested `m`-locus allelic combinations is
   `C(K, m) * (2 ^ m - m - 1)`, independently of `ℓ`; for `m = 2` it is `K (K - 1) / 2`, and
   it grows like `K ^ m`;
2. of the untested pairs, `k₁ k₂` are derived–derived (`D = S`) and `C(k₁, 2) + C(k₂, 2)` are
   derived–ancestral;
3. if each untested pair `c` is an incompatibility on the event `A c`, these events are
   independent, and each has probability `p`, then the number of pairwise incompatibilities
   has the binomial law with parameters `C(K, 2)` and `p`, and its mean is
   `p K (K - 1) / 2`. -/
theorem_wanted orr_snowball_theorem
    (K : ℕ) (ℓ : Fin K → Bool) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (A : Finset (Fin K) × Finset (Fin K) → Set Ω)
    (hA : ∀ c ∈ untestedCombinations ℓ 2, MeasurableSet (A c))
    (hind : iIndepSet (fun c : {c // c ∈ untestedCombinations ℓ 2} => A c.1) P)
    (hp : ∀ c ∈ untestedCombinations ℓ 2, (P (A c)).toReal = p) :
    let k₁ := (Finset.univ.filter fun i => ℓ i = true).card
    let k₂ := (Finset.univ.filter fun i => ℓ i = false).card
    let count : Ω → ℕ := fun ω =>
      ∑ c ∈ untestedCombinations ℓ 2, (A c).indicator (fun _ => (1 : ℕ)) ω
    (∀ m : ℕ, (untestedCombinations ℓ m).card = K.choose m * (2 ^ m - m - 1)) ∧
    ((untestedCombinations ℓ 2).filter fun SD => SD.2 = SD.1).card = k₁ * k₂ ∧
    ((untestedCombinations ℓ 2).filter fun SD => SD.2 ≠ SD.1).card =
      k₁.choose 2 + k₂.choose 2 ∧
    (∀ j : ℕ, P {ω | count ω = j} =
      ENNReal.ofReal (((K.choose 2).choose j : ℝ) * p ^ j * (1 - p) ^ (K.choose 2 - j))) ∧
    ∫ ω, (count ω : ℝ) ∂P = p * ((K : ℝ) * ((K : ℝ) - 1) / 2)

/-! ## Gillespie–Orr extreme-value theory of the mutational landscape -/

/-- The `k`-th largest of the fitnesses `W 0 ω, …, W (n - 1) ω`, counted from `k = 1` (the
fittest); it is `0` when `k > n`, and the index `k = 0` repeats `k = 1`. -/
noncomputable def rankedFitness {Ω : Type*} (W : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  (((List.range n).map (fun i => W i ω)).mergeSort (fun x y => decide (y ≤ x))).getD (k - 1) 0

/-- **Gillespie–Orr extreme-value theorem for adaptive walks** (Gillespie 1984; Orr 2002).
Let the fitnesses `W i` of `n` alleles be i.i.d. with a law in the Gumbel domain of
attraction: `P(W 0 ≤ a n * x + b n) ^ n → exp (-exp (-x))` for every `x`, with `a n > 0`.
Let `E k` be i.i.d. unit exponentials. Then:

1. (Gillespie) for every `r`, the normalised spacings
   `(W_(k+1) - W_(k+2)) / a n`, `k = 0, …, r - 1`, between the ranked fitnesses converge
   jointly in distribution to the independent exponentials `E k / (k + 1)` of means
   `1 / (k + 1)`;
2. (Orr) if the wild type has rank `i` (so `i - 1` fitter one-step mutants), and under strong
   selection and weak mutation the fixation probability of the mutant of rank `j < i` is
   proportional to its selection coefficient `W_(j) - W_(i)`, then the probability
   `E[(W_(j) - W_(i)) / ∑_{l < i} (W_(l) - W_(i))]` of the step from rank `i` to rank `j`
   converges to `(1 / (i - 1)) * ∑_{k = j}^{i - 1} 1 / k`, whatever the fitness law. -/
theorem_wanted gillespie_orr_extreme_value_landscape
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (W : ℕ → Ω → ℝ) (hindep : iIndepFun W P) (hident : ∀ i, IdentDistrib (W i) (W 0) P P)
    (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hgumbel : ∀ x : ℝ, Tendsto (fun n : ℕ => (P {ω | W 0 ω ≤ a n * x + b n}).toReal ^ n)
      atTop (𝓝 (Real.exp (-Real.exp (-x)))))
    (E : ℕ → Ω' → ℝ) (hEindep : iIndepFun E Q) (hElaw : ∀ k, HasLaw (E k) (expMeasure 1) Q) :
    (∀ r : ℕ, TendstoInDistribution
      (fun n ω => fun k : Fin r =>
        (rankedFitness W n ((k : ℕ) + 1) ω - rankedFitness W n ((k : ℕ) + 2) ω) / a n)
      atTop (fun ω => fun k : Fin r => E (k : ℕ) ω / ((k : ℝ) + 1)) (fun _ => P) Q) ∧
    ∀ i j : ℕ, 1 ≤ j → j < i →
      Tendsto (fun n : ℕ => ∫ ω,
          (rankedFitness W n j ω - rankedFitness W n i ω) /
            ∑ l ∈ Finset.Ico 1 i, (rankedFitness W n l ω - rankedFitness W n i ω) ∂P)
        atTop (𝓝 (1 / ((i : ℝ) - 1) * ∑ k ∈ Finset.Ico j i, 1 / (k : ℝ)))

/-! ## Gillespie's within-generation variance penalty -/

/-- **Gillespie's within-generation variance theorem** (Gillespie 1974). In a haploid
population of size `N` with `n N` carriers of allele `0` and `N - n N` of allele `1`, the
individuals of allele `i` leave independent, identically distributed, nonnegative offspring
numbers `ξ i k` with mean `μ i > 0` and finite variance `σ² i`; `X' N` is the frequency of
allele `0` among the offspring, whose expectation is also that of the next generation after
unbiased sampling of `N` offspring. If `n N / N → x`, then with `x_N = n N / N` and
`w̄(y) = y μ 0 + (1 - y) μ 1`:

1. `E[X' N] - x_N = x_N (1 - x_N) (μ 0 - μ 1) / w̄(x_N)
     - x (1 - x) (μ 1 σ² 0 - μ 0 σ² 1) / (N w̄(x) ^ 3) + o(1 / N)`;
2. in particular, if `μ 0 = μ 1 = μ`, then `N (E[X' N] - x_N) → -x (1 - x) (σ² 0 - σ² 1) / μ²`:
   to order `1 / N` selection acts on `μ i - σ² i / (N μ)`, favouring the allele with the
   smaller offspring-number variance. -/
theorem_wanted gillespie_within_generation_variance_penalty
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Fin 2 → ℕ → Ω → ℝ) (hindep : iIndepFun (fun ik : Fin 2 × ℕ => ξ ik.1 ik.2) P)
    (hident : ∀ i k, IdentDistrib (ξ i k) (ξ i 0) P P)
    (hnonneg : ∀ i k ω, 0 ≤ ξ i k ω) (hL2 : ∀ i, MemLp (ξ i 0) 2 P)
    (hμ : ∀ i, 0 < ∫ ω, ξ i 0 ω ∂P) (x : ℝ) (n : ℕ → ℕ) (hn : ∀ N, n N ≤ N)
    (hnx : Tendsto (fun N : ℕ => (n N : ℝ) / N) atTop (𝓝 x)) :
    let μ : Fin 2 → ℝ := fun i => ∫ ω, ξ i 0 ω ∂P
    let σ2 : Fin 2 → ℝ := fun i => variance (ξ i 0) P
    let xN : ℕ → ℝ := fun N => (n N : ℝ) / N
    let wbar : ℝ → ℝ := fun y => y * μ 0 + (1 - y) * μ 1
    let X' : ℕ → Ω → ℝ := fun N ω =>
      (∑ k ∈ Finset.range (n N), ξ 0 k ω) /
        (∑ k ∈ Finset.range (n N), ξ 0 k ω + ∑ k ∈ Finset.range (N - n N), ξ 1 k ω)
    Tendsto (fun N : ℕ => (N : ℝ) * ((∫ ω, X' N ω ∂P) - xN N -
        xN N * (1 - xN N) * (μ 0 - μ 1) / wbar (xN N))) atTop
      (𝓝 (-(x * (1 - x) * (μ 1 * σ2 0 - μ 0 * σ2 1) / wbar x ^ 3))) ∧
    (μ 0 = μ 1 → Tendsto (fun N : ℕ => (N : ℝ) * ((∫ ω, X' N ω ∂P) - xN N)) atTop
      (𝓝 (-(x * (1 - x) * (σ2 0 - σ2 1) / μ 0 ^ 2))))

/-! ## Gillespie's overdispersed molecular clock -/

/-- Number of completed selective episodes by time `t`: the largest `k` with
`τ 0 + ⋯ + τ (k - 1) ≤ t` (`0` when `t < 0`). -/
noncomputable def episodeCount {Ω : Type*} (τ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  sSup {k : ℕ | ∑ j ∈ Finset.range k, τ j ω ≤ t}

/-- Number of substitutions by time `t` in Gillespie's episodic clock: episode `k` contributes
a burst of `B k` substitutions. -/
noncomputable def substitutionCount {Ω : Type*} (τ : ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ) (t : ℝ)
    (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.range (episodeCount τ t ω), B k ω

/-- **Gillespie's overdispersed molecular clock theorem** (Gillespie 1984). Selective
episodes are separated by i.i.d. positive waiting times `τ k` with mean `m_τ` and variance
`v_τ`, and episode `k` produces a burst of `B k` substitutions; the pairs `(τ k, B k)` are
i.i.d. with `τ 0` independent of `B 0`, and `B 0` has mean `m_B > 0` and variance `v_B`. Let
`N t` be the number of substitutions by time `t`. Then:

1. the index of dispersion `Var (N t) / E (N t)` converges to `v_B / m_B + m_B C_V²` as
   `t → ∞`, where `C_V² = v_τ / m_τ²`;
2. (strict neutrality) if every burst is a single substitution and the waiting times are
   exponential with rate `r`, then `N t` is Poisson with mean `r t` and the index of
   dispersion is `1` for every `t > 0`;
3. (Poisson episodes) if the waiting times are exponential, the limit index of dispersion is
   `E[B²] / E[B] ≥ 1`, with strict inequality iff a burst has at least two substitutions with
   positive probability. -/
theorem_wanted gillespie_overdispersed_molecular_clock
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ)
    (hindep : iIndepFun (fun k ω => (τ k ω, B k ω)) P)
    (hident : ∀ k, IdentDistrib (fun ω => (τ k ω, B k ω)) (fun ω => (τ 0 ω, B 0 ω)) P P)
    (hτB : IndepFun (τ 0) (B 0) P) (hτpos : ∀ k ω, 0 < τ k ω)
    (hτL2 : MemLp (τ 0) 2 P) (hBL2 : MemLp (fun ω => (B 0 ω : ℝ)) 2 P)
    (hBpos : 0 < ∫ ω, (B 0 ω : ℝ) ∂P) :
    let N : ℝ → Ω → ℝ := fun t ω => (substitutionCount τ B t ω : ℝ)
    let mτ := ∫ ω, τ 0 ω ∂P
    let vτ := variance (τ 0) P
    let mB := ∫ ω, (B 0 ω : ℝ) ∂P
    let vB := variance (fun ω => (B 0 ω : ℝ)) P
    Tendsto (fun t => variance (N t) P / ∫ ω, N t ω ∂P) atTop
      (𝓝 (vB / mB + mB * (vτ / mτ ^ 2))) ∧
    ((∀ k ω, B k ω = 1) → ∀ r : ℝ, 0 < r → HasLaw (τ 0) (expMeasure r) P →
      ∀ t : ℝ, 0 < t →
        HasLaw (fun ω => substitutionCount τ B t ω) (poissonMeasure (r * t).toNNReal) P ∧
        variance (N t) P / ∫ ω, N t ω ∂P = 1) ∧
    (∀ r : ℝ, 0 < r → HasLaw (τ 0) (expMeasure r) P →
      vB / mB + mB * (vτ / mτ ^ 2) = (∫ ω, (B 0 ω : ℝ) ^ 2 ∂P) / mB ∧
      1 ≤ vB / mB + mB * (vτ / mτ ^ 2) ∧
      (1 < vB / mB + mB * (vτ / mτ ^ 2) ↔ 0 < P {ω | 2 ≤ B 0 ω}))

/-! ## Kondrashov's deterministic mutation hypothesis -/

/-- The Poisson probability `e^(-ν) ν^j / j!`. -/
noncomputable def poissonWeight (ν : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-ν) * ν ^ j / (j.factorial : ℝ)

/-- One generation of the infinite asexual population with fitness `w k` of a genome carrying
`k` deleterious mutations: selection on the load distribution `p`, then Poisson(`U`) new
mutations per genome. -/
noncomputable def asexualLoadStep (U : ℝ) (w p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), w j * p j / (∑' i, w i * p i) * poissonWeight U (k - j)

/-- **Kimura–Maruyama asexual load (Haldane–Muller principle)** (Kimura and Maruyama 1966;
Kondrashov 1988). If the load distribution `p` of an infinite asexual population is an
equilibrium of selection with fitness `w` followed by Poisson(`U`) mutation, has positive
mean fitness `w̄ = ∑ w k p k`, and its least-loaded class is `m` (`p m > 0` and `p j = 0` for
`j < m`), then `w̄ = w m * e^(-U)`, whatever the fitness function. With `w m = 1` this is the
asexual equilibrium mean fitness `e^(-U)`. -/
theorem_wanted asexual_equilibrium_mean_fitness
    (U : ℝ) (w p : ℕ → ℝ) (hw : 0 < ∑' i, w i * p i)
    (hfix : ∀ k, asexualLoadStep U w p k = p k) (m : ℕ) (hm : 0 < p m)
    (hbelow : ∀ j < m, p j = 0) :
    ∑' i, w i * p i = w m * Real.exp (-U)

/-- Kondrashov's sexual equilibrium under truncation selection, in the Poisson approximation
for free recombination: zygote loads are Poisson(`ν`), the zygotes with fewer than `kc`
mutations survive, offspring inherit a Poisson load with the survivors' mean and receive
Poisson(`U`) new mutations, and `ν` is reproduced. -/
def IsKondrashovSexualEquilibrium (U : ℝ) (kc : ℕ) (ν : ℝ) : Prop :=
  0 < ν ∧
    ν = (∑ j ∈ Finset.range kc, (j : ℝ) * poissonWeight ν j) /
        (∑ j ∈ Finset.range kc, poissonWeight ν j) + U

/-- Sexual mean fitness under truncation selection at `kc`: the probability that a Poisson
(`ν`) load is below `kc`. -/
noncomputable def sexualMeanFitness (kc : ℕ) (ν : ℝ) : ℝ :=
  ∑ j ∈ Finset.range kc, poissonWeight ν j

/-- **Kondrashov's deterministic mutation theorem** (Kondrashov 1988), in the Poisson model
`IsKondrashovSexualEquilibrium` with genomic deleterious mutation rate `U > 0`. Then:

1. for every truncation threshold `kc ≥ 1` a sexual equilibrium exists;
2. at every equilibrium the sexual mean fitness `w̄_sex` is below `1` and equals
   `ν e^(-ν) ν^(kc - 1) / ((kc - 1)! U)`;
3. for any equilibria `ν kc`, `w̄_sex → 1` as `kc → ∞`, whereas the asexual equilibrium mean
   fitness is `e^(-U)` (`asexual_equilibrium_mean_fitness`);
4. hence sex overcomes the two-fold cost, `w̄_sex > 2 e^(-U)`, for all large `kc` when
   `U > log 2`, while `w̄_sex < 2 e^(-U)` at every equilibrium when `U ≤ log 2`. -/
theorem_wanted kondrashov_deterministic_mutation_threshold (U : ℝ) (hU : 0 < U) :
    (∀ kc : ℕ, 1 ≤ kc → ∃ ν, IsKondrashovSexualEquilibrium U kc ν) ∧
    (∀ kc : ℕ, 1 ≤ kc → ∀ ν, IsKondrashovSexualEquilibrium U kc ν →
      sexualMeanFitness kc ν < 1 ∧
      sexualMeanFitness kc ν = ν * poissonWeight ν (kc - 1) / U) ∧
    (∀ ν : ℕ → ℝ, (∀ kc, 1 ≤ kc → IsKondrashovSexualEquilibrium U kc (ν kc)) →
      Tendsto (fun kc => sexualMeanFitness kc (ν kc)) atTop (𝓝 1) ∧
      (Real.log 2 < U →
        ∀ᶠ kc in atTop, 2 * Real.exp (-U) < sexualMeanFitness kc (ν kc))) ∧
    (U ≤ Real.log 2 → ∀ kc : ℕ, 1 ≤ kc → ∀ ν, IsKondrashovSexualEquilibrium U kc ν →
      sexualMeanFitness kc ν < 2 * Real.exp (-U))

end WantedExt.Biology.MutationSelectionAdaptiveWalksWanted
