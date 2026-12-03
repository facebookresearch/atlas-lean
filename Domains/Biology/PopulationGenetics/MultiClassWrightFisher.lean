/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.UniformOn
import MathlibExt.Probability.FiniteMarkovChainConvergence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The Wright–Fisher model with several classes of mutations

Strahov (2026, §1.2.2) considers a Wright–Fisher population of `M` genes (`M = 2N` for `N` diploid
individuals) under the infinitely-many-alleles model, in which the alleles fall into `k` classes:
each generation, each gene of the next generation picks its parent uniformly among the `M` genes
of the current generation, and independently either inherits the allele of its parent, with
probability `1 - (μ_1 + ⋯ + μ_k)`, or mutates to a new allele, never seen before, of class `l`,
with probability `μ_l`. Each allele thus carries the class of the mutation that created it.

The state of the population is a function `x : Fin M → Fin M × Fin k`: gene `i` carries the allele
`x i`, so two genes carry the same allele iff they have the same value, and `(x i).2` is the class
of that allele. After each generation the alleles are relabelled by the smallest gene that carries
them (`offspring`), so a new allele never takes the label of an old one and the state space is
finite. `wrightFisherKernel M μ` is the one-generation transition kernel; it is a Markov kernel
(`isMarkovKernel_wrightFisherKernel`) and has an invariant probability measure, the law of the
population "at statistical equilibrium" (`exists_invariant_wrightFisherKernel`), for `M ≥ 1`,
`k ≥ 1`, `μ_l ≥ 0` and `μ_1 + ⋯ + μ_k ≤ 1`.

The allelic composition of a sample of `n` genes drawn without replacement from such a population
is the statistic of Strahov's Theorem 1.1, the refined Ewens sampling formula of
`Domains.Biology.PopulationGenetics.RefinedEwens`; that statement, with `M = 2N` and
`μ_l = θ_l / (4N)` (so `θ_l = 4Nμ_l`, the convention of `Domains/Biology/README.md`), is in
`WantedExt.Biology.PopulationGenetics.RefinedEwensWanted`.

## References

* E. Strahov, *A refinement of the Ewens sampling formula*, Adv. in Appl. Math. 175 (2026),
  103043; arXiv:2403.05077v3, §1.2.2 and Theorem 1.1.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Domains.Biology.PopulationGenetics.MultiClassWrightFisher

variable {M k : ℕ}

/-- The probability that a gene of the next generation of a Wright–Fisher population of `M` genes
has the parent `p` and the mutation outcome `m`: the parent is uniform among the `M` genes of the
current generation, and independently the gene keeps the allele of its parent (`m = none`) with
probability `1 - (μ_1 + ⋯ + μ_k)` or mutates to a new allele of class `l` (`m = some l`) with
probability `μ_l`. The values are `(1 - ∑_l μ_l) / M` and `μ_l / M`; they form a probability
distribution for `M ≥ 1`, `μ_l ≥ 0` and `∑_l μ_l ≤ 1` (`sum_geneProb`). -/
def geneProb (M : ℕ) (μ : Fin k → ℝ) : Fin M × Option (Fin k) → ℝ
  | (_, none) => (1 - ∑ l, μ l) / M
  | (_, some l) => μ l / M

/-- **One generation of the Wright–Fisher model with `k` classes of mutations**, given its
randomness. In the current generation gene `i` carries the allele `x i`, two genes carrying the
same allele iff their values agree, and `(x i).2` is the class of that allele. Gene `i` of the
next generation has the parent `(g i).1` and the mutation outcome `(g i).2`. Two genes `i, i'` of
the next generation carry the same allele iff `i' = i`, or neither mutated and their parents
carried the same allele; gene `i` gets the label of the smallest gene that carries its allele,
and the class of its parent's allele, or the class `l` of its mutation if `(g i).2 = some l`. -/
def offspring (x : Fin M → Fin M × Fin k) (g : Fin M → Fin M × Option (Fin k)) (i : Fin M) :
    Fin M × Fin k :=
  (({i' | i' = i ∨ ((g i).2 = none ∧ (g i').2 = none ∧ x (g i).1 = x (g i').1)} :
      Finset (Fin M)).min' ⟨i, by simp⟩,
    (g i).2.getD (x (g i).1).2)

/-- **The Wright–Fisher model with `k` classes of mutations** (Strahov 2026, §1.2.2): the
transition kernel of one generation of a population of `M` genes with mutation probabilities
`μ_1, …, μ_k` per gene and per generation. From the state `x`, the genes of the next generation
choose their parents and mutation outcomes independently, gene `i` the pair `g i` with probability
`geneProb M μ (g i)`, and the next state is `offspring x g`. It is a Markov kernel for `M ≥ 1`,
`μ_l ≥ 0` and `μ_1 + ⋯ + μ_k ≤ 1` (`isMarkovKernel_wrightFisherKernel`). -/
def wrightFisherKernel (M : ℕ) (μ : Fin k → ℝ) :
    Kernel (Fin M → Fin M × Fin k) (Fin M → Fin M × Fin k) :=
  Kernel.ofFunOfCountable fun x =>
    ∑ g : Fin M → Fin M × Option (Fin k),
      ENNReal.ofReal (∏ i, geneProb M μ (g i)) • Measure.dirac (offspring x g)

variable {μ : Fin k → ℝ}

-- The probabilities of one gene are nonnegative.
lemma geneProb_nonneg (hμ : ∀ l, 0 ≤ μ l) (hμ1 : ∑ l, μ l ≤ 1) (q : Fin M × Option (Fin k)) :
    0 ≤ geneProb M μ q := by
  rcases q with ⟨p, _ | l⟩
  · exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · exact div_nonneg (hμ l) (Nat.cast_nonneg _)

/-- The parent and the mutation outcome of one gene have a probability distribution, for
`M ≥ 1`. -/
theorem sum_geneProb [NeZero M] : ∑ q : Fin M × Option (Fin k), geneProb M μ q = 1 := by
  rw [Fintype.sum_prod_type]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hq : ∀ p : Fin M, ∑ m : Option (Fin k), geneProb M μ (p, m) = 1 / M := by
    intro p
    rw [Fintype.sum_option]
    simp only [geneProb]
    rw [← sum_div, ← add_div]
    congr 1
    ring
  simp only [hq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

-- The total probability of the randomness of one generation.
private lemma sum_prod_geneProb [NeZero M] :
    ∑ g : Fin M → Fin M × Option (Fin k), ∏ i, geneProb M μ (g i) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin M => (univ : Finset (Fin M × Option (Fin k))))
    fun _ q => geneProb M μ q
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp [sum_geneProb]

/-- The transition kernel of the Wright–Fisher model with `k` classes of mutations is a Markov
kernel, for `M ≥ 1`, `μ_l ≥ 0` and `μ_1 + ⋯ + μ_k ≤ 1`. -/
theorem isMarkovKernel_wrightFisherKernel [NeZero M] (hμ : ∀ l, 0 ≤ μ l)
    (hμ1 : ∑ l, μ l ≤ 1) : IsMarkovKernel (wrightFisherKernel M μ) := by
  refine ⟨fun x => ⟨?_⟩⟩
  change (∑ g : Fin M → Fin M × Option (Fin k),
    ENNReal.ofReal (∏ i, geneProb M μ (g i)) • Measure.dirac (offspring x g)) Set.univ = 1
  have h : (∑ g : Fin M → Fin M × Option (Fin k),
      ENNReal.ofReal (∏ i, geneProb M μ (g i)) • Measure.dirac (offspring x g)) Set.univ =
      ∑ g : Fin M → Fin M × Option (Fin k), ENNReal.ofReal (∏ i, geneProb M μ (g i)) := by
    simp
  rw [h, ← ENNReal.ofReal_sum_of_nonneg fun g _ => prod_nonneg fun i _ =>
    geneProb_nonneg hμ hμ1 (g i), sum_prod_geneProb, ENNReal.ofReal_one]

/-- **The Wright–Fisher model with `k` classes of mutations has a stationary law**: its
transition kernel has an invariant probability measure, for `M ≥ 1`, `k ≥ 1`, `μ_l ≥ 0` and
`μ_1 + ⋯ + μ_k ≤ 1`. -/
theorem exists_invariant_wrightFisherKernel [NeZero M] [NeZero k] (hμ : ∀ l, 0 ≤ μ l)
    (hμ1 : ∑ l, μ l ≤ 1) :
    ∃ π : Measure (Fin M → Fin M × Fin k), IsProbabilityMeasure π ∧
      (wrightFisherKernel M μ).Invariant π := by
  classical
  have := isMarkovKernel_wrightFisherKernel (M := M) hμ hμ1
  set κ := wrightFisherKernel M μ
  set P : Matrix (Fin M → Fin M × Fin k) (Fin M → Fin M × Fin k) ℝ := fun x y => (κ x).real {y}
  have hP : P ∈ Matrix.rowStochastic ℝ _ := by
    refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun x y => measureReal_nonneg, fun x => ?_⟩
    change ∑ y, (κ x).real {y} = 1
    rw [sum_measureReal_singleton, coe_univ, probReal_univ]
  obtain ⟨p, hp0, hp1, hpP⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hP
  refine ⟨∑ y, ENNReal.ofReal (p y) • Measure.dirac y, ⟨?_⟩, ?_⟩
  · have h : (∑ y, ENNReal.ofReal (p y) • Measure.dirac y) Set.univ =
        ∑ y, ENNReal.ofReal (p y) := by simp
    rw [h, ← ENNReal.ofReal_sum_of_nonneg fun y _ => hp0 y, hp1, ENNReal.ofReal_one]
  · refine Measure.ext_iff_singleton.mpr fun y => ?_
    rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable κ)]
    have hy : ∀ x, κ x {y} = ENNReal.ofReal (P x y) := fun x => by
      simp only [P, measureReal_def]
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hl : ∫⁻ x, κ x {y} ∂(∑ x, ENNReal.ofReal (p x) • Measure.dirac x) =
        ∑ x, ENNReal.ofReal (p x) * κ x {y} := by
      simp [lintegral_finsetSum_measure]
    have hr : (∑ x, ENNReal.ofReal (p x) • Measure.dirac x) {y} = ENNReal.ofReal (p y) := by
      simp [Measure.dirac_apply' _ (measurableSet_singleton y), Set.indicator_apply]
    rw [hl, hr]
    simp_rw [hy, ← ENNReal.ofReal_mul (hp0 _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hp0 x) measureReal_nonneg]
    have hstat : ∑ x, p x * P x y = p y := by
      have := congrFun hpP y
      simpa [Matrix.vecMul, dotProduct] using this
    rw [hstat]

/-- A sample of `n` genes drawn without replacement from a population of `M` genes is uniform on
the injective maps `Fin n → Fin M`; its law is a probability measure for `n ≤ M`. -/
theorem isProbabilityMeasure_uniformOn_injective {n : ℕ} (hn : n ≤ M) :
    IsProbabilityMeasure (uniformOn {s : Fin n → Fin M | Function.Injective s}) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _)
    ⟨Fin.castLE hn, Fin.castLE_injective hn⟩

end Domains.Biology.PopulationGenetics.MultiClassWrightFisher
