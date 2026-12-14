/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Linkage
public import Domains.Biology.PopulationGenetics.Selection
public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Two-locus haploid Wright–Fisher chain with multiplicative selection

For a haploid population of $2N$ chromosomes with $N \ge 1$ and two loci with alleles $P$ and
$Q$, a census $c$ counts the four chromosomes $PP$, $PQ$, $QP$ and $QQ$, with total $2N$
(`Census`), and $x = c / (2N)$ is its vector of chromosome frequencies (`censusFreq`). Let
$p_j$ and $p_k$ be the frequencies of $P$ at the two loci, $q_j = 1 - p_j$, $q_k = 1 - p_k$, and
$D = x_{PP} x_{QQ} - x_{PQ} x_{QP}$ the linkage disequilibrium. With selection coefficients
$s_j, s_k \in (-2, 2)$, allele $P$ has relative fitness $1 + s_j / 2$ at the first locus and
$1 + s_k / 2$ at the second, $Q$ has $1 - s_j / 2$ and $1 - s_k / 2$, and fitnesses multiply
between the loci (`haploidFitness`). Selection, then random mating and meiosis with
recombination rate $r \in [0, 1]$, give the propagule frequencies (`propagules`).

`twoLocusHaploidWrightFisherChain` gives, for every census $c_0$, a probability measure on
sequences of censuses together with its defining conditions. At every census the mean fitness
is $\bar W = \phi_j \phi_k + s_j s_k D > 0$, where $\phi_j = 1 + s_j (p_j - q_j) / 2$ and
$\phi_k = 1 + s_k (p_k - q_k) / 2$, and the propagules have the allele frequencies
$p_j + (s_j p_j q_j \phi_k + s_k (2 - \phi_j) D) / \bar W$ and
$p_k + (s_k p_k q_k \phi_j + s_j (2 - \phi_k) D) / \bar W$ and the linkage disequilibrium
$(1 - r) (1 - s_j^2 / 4) (1 - s_k^2 / 4) D / \bar W^2$. Under the measure the first census is
$c_0$ with probability one, and for every finite history $h_0, \dots, h_n$ of censuses and every
count vector $y$, the probability that the chain follows the history and then has census $y$ is
the probability of the history times the multinomial mass at $y$ of $2N$ draws from the
propagule frequencies of $h_n$.

## Implementation notes

The measure is the Ionescu–Tulcea trajectory law (`ProbabilityTheory.Kernel.traj`) started at
$c_0$, whose kernel at each step reads the latest census $c$ and draws the next one from
MathlibExt's multinomial law `ProbabilityTheory.multinomial` of $2N$ throws with the cell
probabilities `propagules N sj sk r c`, read as a census. Splitting the trajectory up to time
$n + 1$ at time $n$ (`ProbabilityTheory.Kernel.partialTraj_succ_eq_comp`) gives the one-step
identity. For the recursions, recombination keeps the allele frequencies and multiplies the
linkage disequilibrium by $1 - r$ (`alleleFreqFst_recombine`, `alleleFreqSnd_recombine` and
`linkageDiseq_recombine`), and the fitnesses $w$ of `haploidFitness` satisfy
$w_{PP} w_{QQ} = w_{PQ} w_{QP} = (1 - s_j^2 / 4) (1 - s_k^2 / 4)$. The value of
`twoLocusHaploidWrightFisherChain` is not exposed: its conditions specify it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Linkage
open MathlibExt.Biology.PopulationGenetics.Selection
open scoped BigOperators

namespace WantedExt.Biology.TwoLocusWrightFisherWanted

/-- A census of `2 * N` haploid chromosomes; `true` denotes `P` and `false` denotes `Q`
at each locus, so the cells are `PP`, `PQ`, `QP` and `QQ`. -/
abbrev Census (N : ℕ) := {c : Bool × Bool → ℕ // ∑ g, c g = 2 * N}

/-- Chromosome frequencies at a census immediately after sampling. -/
noncomputable def censusFreq (N : ℕ) (c : Census N) (g : Bool × Bool) : ℝ :=
  (c.val g : ℝ) / (2 * N : ℕ)

/-- Two-locus haploid fitness, multiplicative between loci: allele `P` (`true`) has relative
fitness `1 + sj / 2` at the first locus and `1 + sk / 2` at the second, allele `Q` (`false`) has
`1 - sj / 2` and `1 - sk / 2`, and a chromosome's fitness is the product of its two locus
fitnesses. -/
noncomputable def haploidFitness (sj sk : ℝ) (g : Bool × Bool) : ℝ :=
  (if g.1 then 1 + sj / 2 else 1 - sj / 2) *
    (if g.2 then 1 + sk / 2 else 1 - sk / 2)

/-- Deterministic propagule frequencies after selection, then random mating and meiosis
with recombination rate `r`. -/
noncomputable def propagules (N : ℕ) (sj sk r : ℝ) (c : Census N) : Bool × Bool → ℝ :=
  recombine r (select (censusFreq N c) (haploidFitness sj sk))

end WantedExt.Biology.TwoLocusWrightFisherWanted

end

public section

namespace WantedExt.Biology.TwoLocusWrightFisherWanted

section Helpers

open MeasureTheory ProbabilityTheory Finset Preorder
open MathlibExt.Biology.PopulationGenetics.Linkage
open MathlibExt.Biology.PopulationGenetics.Selection
open scoped BigOperators ENNReal

/-! ### The recursions -/

-- Each haplotype fitness is positive when both selection coefficients lie in `(-2, 2)`.
private lemma haploidFitness_pos {sj sk : ℝ} (hsj : -2 < sj ∧ sj < 2) (hsk : -2 < sk ∧ sk < 2)
    (g : Bool × Bool) : 0 < haploidFitness sj sk g := by
  unfold haploidFitness
  apply mul_pos <;> split_ifs <;> linarith [hsj.1, hsj.2, hsk.1, hsk.2]

private lemma censusFreq_nonneg {N : ℕ} (c : Census N) (g : Bool × Bool) :
    0 ≤ censusFreq N c g := by
  unfold censusFreq
  positivity

private lemma sum_censusFreq {N : ℕ} (hN : 0 < N) (c : Census N) :
    ∑ g, censusFreq N c g = 1 := by
  unfold censusFreq
  rw [← Finset.sum_div, ← Nat.cast_sum, c.property]
  exact div_self (Nat.cast_ne_zero.2 (by omega))

-- Mean fitness, allele frequencies and linkage disequilibrium after multiplicative selection
-- and recombination, for any haplotype frequency vector.
private lemma recursions {sj sk : ℝ} {x : Bool × Bool → ℝ} (hx0 : ∀ g, 0 ≤ x g)
    (hx1 : ∑ g, x g = 1) (hsj : -2 < sj ∧ sj < 2) (hsk : -2 < sk ∧ sk < 2) (r : ℝ) :
    let pj := alleleFreqFst x true
    let qj := 1 - pj
    let pk := alleleFreqSnd x true
    let qk := 1 - pk
    let D := linkageDiseq x
    let phij := 1 + sj * (pj - qj) / 2
    let phik := 1 + sk * (pk - qk) / 2
    let W := phij * phik + sj * sk * D
    meanFitness x (haploidFitness sj sk) = W ∧
    0 < W ∧
    alleleFreqFst (recombine r (select x (haploidFitness sj sk))) true =
      pj + (sj * pj * qj * phik + sk * (2 - phij) * D) / W ∧
    alleleFreqSnd (recombine r (select x (haploidFitness sj sk))) true =
      pk + (sk * pk * qk * phij + sj * (2 - phik) * D) / W ∧
    linkageDiseq (recombine r (select x (haploidFitness sj sk))) =
      (1 - r) * (1 - sj ^ 2 / 4) * (1 - sk ^ 2 / 4) * D / W ^ 2 := by
  intro pj qj pk qk D phij phik W
  have hd : x (false, false) = 1 - x (true, true) - x (true, false) - x (false, true) := by
    rw [sum_four] at hx1
    linarith
  have hmean : meanFitness x (haploidFitness sj sk) = W := by
    simp only [W, phij, phik, qj, qk, pj, pk, D, meanFitness, haploidFitness, alleleFreqFst,
      alleleFreqSnd, linkageDiseq, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [hd]
    ring
  have hWpos : 0 < W := hmean ▸ meanFitness_pos hx0 hx1 (haploidFitness_pos hsj hsk)
  have hsel : ∑ g, select x (haploidFitness sj sk) g = 1 := sum_select (hmean ▸ hWpos.ne')
  have hW : W ≠ 0 := hWpos.ne'
  refine ⟨hmean, hWpos, ?_, ?_, ?_⟩
  · rw [alleleFreqFst_recombine hsel]
    simp only [alleleFreqFst, select, hmean, Fintype.sum_bool]
    field_simp
    simp only [W, phij, phik, qj, qk, pj, pk, D, haploidFitness, alleleFreqFst,
      alleleFreqSnd, linkageDiseq, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [hd]
    ring
  · rw [alleleFreqSnd_recombine hsel]
    simp only [alleleFreqSnd, select, hmean, Fintype.sum_bool]
    field_simp
    simp only [W, phij, phik, qj, qk, pj, pk, D, haploidFitness, alleleFreqFst,
      alleleFreqSnd, linkageDiseq, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [hd]
    ring
  · rw [linkageDiseq_recombine hsel]
    simp only [linkageDiseq, select, hmean]
    field_simp
    simp only [D, linkageDiseq, haploidFitness]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

private lemma propagules_nonneg {N : ℕ} {sj sk r : ℝ} (hN : 0 < N) (hsj : -2 < sj ∧ sj < 2)
    (hsk : -2 < sk ∧ sk < 2) (hr : 0 ≤ r ∧ r ≤ 1) (c : Census N) (g : Bool × Bool) :
    0 ≤ propagules N sj sk r c g :=
  recombine_nonneg
    (select_nonneg (censusFreq_nonneg c) (sum_censusFreq hN c) (haploidFitness_pos hsj hsk))
    hr.1 hr.2 g

private lemma sum_propagules {N : ℕ} {sj sk : ℝ} (hN : 0 < N) (hsj : -2 < sj ∧ sj < 2)
    (hsk : -2 < sk ∧ sk < 2) (r : ℝ) (c : Census N) : ∑ g, propagules N sj sk r c g = 1 :=
  sum_recombine (sum_select
    (meanFitness_pos (censusFreq_nonneg c) (sum_censusFreq hN c)
      (haploidFitness_pos hsj hsk)).ne') r

/-! ### The chain -/

private instance (N : ℕ) : DiscreteMeasurableSpace (Census N) :=
  ⟨fun s => s.to_countable.measurableSet⟩

-- A count vector read as a census, or the census of `2 * N` chromosomes `PP` when its total is
-- not `2 * N`.
private def toCensus (N : ℕ) (y : Bool × Bool → ℕ) : Census N :=
  if h : ∑ g, y g = 2 * N then ⟨y, h⟩
  else ⟨fun g => if g = (true, true) then 2 * N else 0, by simp⟩

private lemma map_toCensus_apply (N : ℕ) (p : PMF (Bool × Bool → ℕ))
    (hp : ∀ y, ∑ g, y g ≠ 2 * N → p y = 0) (c : Census N) :
    p.map (toCensus N) c = p c.val := by
  rw [PMF.map_apply, tsum_eq_single c.val]
  · rw [ite_eq_left]
    simp [toCensus, c.property]
  · intro b hb
    by_cases hs : ∑ g, b g = 2 * N
    · rw [ite_eq_right]
      intro hc
      apply hb
      rw [hc, toCensus, dite_eq_left hs]
    · rw [hp b hs]
      simp

-- The law of the next census: `2 * N` draws with replacement from the cell probabilities `p`.
private noncomputable def nextCensusLaw (N : ℕ) (p : Bool × Bool → ℝ) (hp₀ : ∀ g, 0 ≤ p g)
    (hp₁ : ∑ g, p g = 1) : PMF (Census N) :=
  (multinomial (2 * N) p hp₀ hp₁).map (toCensus N)

private lemma nextCensusLaw_apply (N : ℕ) (p : Bool × Bool → ℝ) (hp₀ : ∀ g, 0 ≤ p g)
    (hp₁ : ∑ g, p g = 1) (c : Census N) :
    nextCensusLaw N p hp₀ hp₁ c = multinomial (2 * N) p hp₀ hp₁ c.val :=
  map_toCensus_apply N _ (fun y hy => by
    rw [multinomial_apply, multinomialReal_of_sum_ne hy, ENNReal.ofReal_zero]) c

section Chain

variable {N : ℕ} (q : Census N → PMF (Census N))

-- The transition kernel of a census chain whose next census has law `q c`.
private noncomputable def stepKernel : Kernel (Census N) (Census N) :=
  Kernel.ofFunOfCountable fun c => (q c).toMeasure

private instance : IsMarkovKernel (stepKernel q) :=
  ⟨fun c => by
    change IsProbabilityMeasure (q c).toMeasure
    infer_instance⟩

-- The kernel of step `n`, which reads the latest census of a history.
private noncomputable def historyKernel (n : ℕ) : Kernel (Π _ : Iic n, Census N) (Census N) :=
  (stepKernel q).comap (fun x => x ⟨n, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

private instance (n : ℕ) : IsMarkovKernel (historyKernel q n) := by
  unfold historyKernel
  infer_instance

-- The chain started at `c₀`: the Ionescu–Tulcea trajectory law of the history kernels.
private noncomputable def chain (c₀ : Census N) : Measure (ℕ → Census N) :=
  Kernel.traj (X := fun _ => Census N) (historyKernel q) 0 (fun _ => c₀)

private instance (c₀ : Census N) : IsProbabilityMeasure (chain q c₀) := by
  unfold chain
  infer_instance

-- One step of a trajectory: the mass that `partialTraj` from `m` to `m + 1` puts on the
-- restriction of a path `y`. Adapted from the private `partialTraj_succ_self_singleton` of
-- `Domains.Biology.Epidemiology.RenewalEliminationProbability`, which states it for
-- `ℕ`-valued paths.
private lemma partialTraj_succ_self_singleton (y : ℕ → Census N) (m : ℕ)
    (z : Π _ : Iic m, Census N) :
    Kernel.partialTraj (X := fun _ => Census N) (historyKernel q) m (m + 1) z
        {fun i : Iic (m + 1) => y i} =
      ({fun i : Iic m => y i} : Set (Π _ : Iic m, Census N)).indicator
        (fun _ => historyKernel q m (fun i => y i) {y (m + 1)}) z := by
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply' _ (by fun_prop) _ (measurableSet_singleton _),
    Kernel.id_prod_apply' _ _ MeasurableSet.of_discrete,
    Kernel.map_apply' _ (by fun_prop) _ MeasurableSet.of_discrete]
  by_cases hz : z = fun i : Iic m => y i
  · subst hz
    rw [Set.indicator_of_mem (Set.mem_singleton _)]
    congr 1
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      simpa [IicProdIoc, MeasurableEquiv.piSingleton] using congrFun h ⟨m + 1, mem_Iic.2 le_rfl⟩
    · rintro rfl
      funext i
      by_cases hi : (i : ℕ) ≤ m
      · simp [IicProdIoc, hi]
      · have : (i : ℕ) = m + 1 := by have := mem_Iic.1 i.2; omega
        simp only [IicProdIoc, hi, dite_false]
        obtain ⟨i, hi'⟩ := i
        simp only at this
        subst this
        rfl
  · rw [Set.indicator_of_notMem (by simpa using hz)]
    convert measure_empty (μ := historyKernel q m z)
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    apply hz
    funext i
    simpa [IicProdIoc, mem_Iic.1 i.2] using
      congrFun h ⟨i, mem_Iic.2 ((mem_Iic.1 i.2).trans m.le_succ)⟩

-- The chain starts at `c₀`.
private lemma chain_eval_zero (c₀ : Census N) : chain q c₀ {ω | ω 0 = c₀} = 1 := by
  have hset : {ω : ℕ → Census N | ω 0 = c₀} =
      frestrictLe (π := fun _ : ℕ => Census N) 0 ⁻¹' {fun _ : Iic 0 => c₀} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hω
      funext i
      have hi : (i : ℕ) = 0 := Nat.le_zero.1 (mem_Iic.1 i.2)
      simp only [frestrictLe_apply, hi, hω]
    · intro hω
      exact congrFun hω ⟨0, mem_Iic.2 le_rfl⟩
  rw [hset, chain, ← Measure.map_apply (measurable_frestrictLe _) (measurableSet_singleton _),
    Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton _)]

-- One step of the chain: a history of length `n + 1` followed by the census `c'` has the
-- probability of the history times the transition mass from its last census to `c'`.
private lemma chain_history_succ (c₀ : Census N) (n : ℕ) (h : Fin (n + 1) → Census N)
    (c' : Census N) :
    chain q c₀ {ω | (∀ i : Fin (n + 1), ω i.val = h i) ∧ ω (n + 1) = c'} =
      chain q c₀ {ω | ∀ i : Fin (n + 1), ω i.val = h i} * q (h (Fin.last n)) c' := by
  classical
  let y : ℕ → Census N := fun i => if hi : i < n + 1 then h ⟨i, hi⟩ else c'
  have hA : {ω : ℕ → Census N | ∀ i : Fin (n + 1), ω i.val = h i} =
      frestrictLe (π := fun _ : ℕ => Census N) n ⁻¹' {fun i : Iic n => y i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hω
      funext i
      have hi : (i : ℕ) < n + 1 := Nat.lt_succ_of_le (mem_Iic.1 i.2)
      simp only [frestrictLe_apply, y, dite_eq_left hi]
      exact hω ⟨i, hi⟩
    · intro hω i
      have := congrFun hω ⟨i, mem_Iic.2 (Nat.le_of_lt_succ i.2)⟩
      simp only [frestrictLe_apply, y, dite_eq_left i.2] at this
      exact this
  have hB : {ω : ℕ → Census N | (∀ i : Fin (n + 1), ω i.val = h i) ∧ ω (n + 1) = c'} =
      frestrictLe (π := fun _ : ℕ => Census N) (n + 1) ⁻¹' {fun i : Iic (n + 1) => y i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hω, hc⟩
      funext i
      by_cases hi : (i : ℕ) < n + 1
      · simp only [frestrictLe_apply, y, dite_eq_left hi]
        exact hω ⟨i, hi⟩
      · have hin : (i : ℕ) = n + 1 := by have := mem_Iic.1 i.2; omega
        simp only [frestrictLe_apply, y, dite_eq_right hi]
        rw [hin]
        exact hc
    · intro hω
      refine ⟨fun i => ?_, ?_⟩
      · have := congrFun hω ⟨i, mem_Iic.2 (Nat.le_succ_of_le (Nat.le_of_lt_succ i.2))⟩
        simp only [frestrictLe_apply, y, dite_eq_left i.2] at this
        exact this
      · have := congrFun hω ⟨n + 1, mem_Iic.2 le_rfl⟩
        simp only [frestrictLe_apply, y, dite_eq_right (lt_irrefl _)] at this
        exact this
  rw [hA, hB, chain,
    ← Measure.map_apply (measurable_frestrictLe _) (measurableSet_singleton _),
    ← Measure.map_apply (measurable_frestrictLe _) (measurableSet_singleton _),
    Kernel.traj_map_frestrictLe_apply, Kernel.traj_map_frestrictLe_apply,
    Kernel.partialTraj_succ_eq_comp (Nat.zero_le n),
    Kernel.comp_apply' _ _ _ (measurableSet_singleton _)]
  simp_rw [partialTraj_succ_self_singleton q y n]
  rw [lintegral_indicator_const (measurableSet_singleton _), mul_comm]
  congr 1
  have hyn : y n = h (Fin.last n) := by
    simp only [y, dite_eq_left (Nat.lt_succ_self n)]
    rfl
  have hyn1 : y (n + 1) = c' := by simp only [y, dite_eq_right (lt_irrefl _)]
  change (q (y n)).toMeasure {y (n + 1)} = _
  rw [hyn, hyn1, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

end Chain

end Helpers

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Linkage
open MathlibExt.Biology.PopulationGenetics.Selection
open scoped BigOperators

/-- **Two-locus haploid Wright–Fisher chain with multiplicative selection.**
The probability law on census sequences starting at `c₀`, together with its defining
conditions. For a nonempty population of `2 * N` chromosomes, selection coefficients
in `(-2, 2)` and recombination rate in `[0, 1]`, selection followed by random mating and
meiosis gives the deterministic propagules and the displayed allele-frequency and
linkage-disequilibrium recursions, with positive mean fitness
`W = phij * phik + sj * sk * D`. The condition `0 < N` supplies the source's nonempty
population and makes the census-frequency denominator positive.

The next census is a multinomial sample of `2 * N` juveniles drawn with replacement
from the propagules. The joint-event identity specifies its conditional law given
the entire finite history, on histories of positive probability, using only the
latest census. It also holds on histories of probability zero. All census totals
are `2 * N` by their type.

Source: N. H. Barton and S. P. Otto, "Evolution of recombination due to random drift",
Genetics 169 (2005), 2353–2370, p. 2356 and Appendix A, pp. 2367–2368, equations (A1),
(A2a) and (A2b), https://doi.org/10.1534/genetics.104.032821.
See also J. Felsenstein, Genetics 78 (1974), 737–756, pp. 739, 744–746,
https://doi.org/10.1093/genetics/78.2.737; W. G. Hill and A. Robertson, Genetical Research
8 (1966), 269–294, pp. 271, 273, https://doi.org/10.1017/S0016672300010156. -/
noncomputable def twoLocusHaploidWrightFisherChain (N : ℕ) (sj sk r : ℝ) (hN : 0 < N)
    (hsj : -2 < sj ∧ sj < 2) (hsk : -2 < sk ∧ sk < 2) (hr : 0 ≤ r ∧ r ≤ 1)
    (c₀ : Census N) :
    {P : Measure (ℕ → Census N) //
      (∀ c : Census N,
        let x := censusFreq N c
        let pj := alleleFreqFst x true
        let qj := 1 - pj
        let pk := alleleFreqSnd x true
        let qk := 1 - pk
        let D := linkageDiseq x
        let phij := 1 + sj * (pj - qj) / 2
        let phik := 1 + sk * (pk - qk) / 2
        let W := phij * phik + sj * sk * D
        meanFitness x (haploidFitness sj sk) = W ∧
        0 < W ∧
        alleleFreqFst (propagules N sj sk r c) true =
          pj + (sj * pj * qj * phik + sk * (2 - phij) * D) / W ∧
        alleleFreqSnd (propagules N sj sk r c) true =
          pk + (sk * pk * qk * phij + sj * (2 - phik) * D) / W ∧
        linkageDiseq (propagules N sj sk r c) =
          (1 - r) * (1 - sj ^ 2 / 4) * (1 - sk ^ 2 / 4) * D / W ^ 2) ∧
      IsProbabilityMeasure P ∧
      P {ω | ω 0 = c₀} = 1 ∧
      ∃ (hp₀ : ∀ (c : Census N) (g : Bool × Bool), 0 ≤ propagules N sj sk r c g)
        (hp₁ : ∀ c : Census N, ∑ g, propagules N sj sk r c g = 1),
        ∀ (n : ℕ) (h : Fin (n + 1) → Census N) (y : Bool × Bool → ℕ),
          P {ω | (∀ i : Fin (n + 1), ω i.val = h i) ∧ (ω (n + 1)).val = y} =
            P {ω | ∀ i : Fin (n + 1), ω i.val = h i} *
              multinomial (2 * N) (propagules N sj sk r (h (Fin.last n)))
                (hp₀ (h (Fin.last n))) (hp₁ (h (Fin.last n))) y} :=
  ⟨chain (fun c => nextCensusLaw N (propagules N sj sk r c) (propagules_nonneg hN hsj hsk hr c)
      (sum_propagules hN hsj hsk r c)) c₀,
    fun c => recursions (censusFreq_nonneg c) (sum_censusFreq hN c) hsj hsk r,
    inferInstance, chain_eval_zero _ c₀, propagules_nonneg hN hsj hsk hr,
    sum_propagules hN hsj hsk r, fun n h y => by
      by_cases hy : ∑ g, y g = 2 * N
      · have key := chain_history_succ (fun c => nextCensusLaw N (propagules N sj sk r c)
          (propagules_nonneg hN hsj hsk hr c) (sum_propagules hN hsj hsk r c)) c₀ n h ⟨y, hy⟩
        rw [nextCensusLaw_apply] at key
        convert key using 3
        ext ω
        simp only [Subtype.ext_iff]
      · have hempty : {ω : ℕ → Census N |
            (∀ i : Fin (n + 1), ω i.val = h i) ∧ (ω (n + 1)).val = y} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hω
          exact hy (hω ▸ (ω (n + 1)).property)
        rw [hempty, measure_empty, multinomial_apply, multinomialReal_of_sum_ne hy,
          ENNReal.ofReal_zero, mul_zero]⟩

end WantedExt.Biology.TwoLocusWrightFisherWanted

end
