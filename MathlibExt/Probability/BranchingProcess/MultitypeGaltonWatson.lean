/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Data.Matrix.Mul

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Multitype Galton–Watson processes

A multitype Galton–Watson process has a finite set `ι` of types. It starts from one individual
of type `i`, and every individual of type `j` of generation `k` independently leaves offspring
whose numbers of each type form a random vector `x : ι → ℕ` with law `ν j` (the offspring law of
type `j`, a probability measure on `ι → ℕ`). We describe the process by the laws of its
generation vectors `Z_k : ι → ℕ` (the numbers of individuals of each type in generation `k`):
`law ν i 0 = δ_{e_i}` and `law ν i (k + 1) = (law ν i k).bind (offspringSum ν)`, where
`offspringSum ν z`, the law of the total offspring of a generation with `z j` individuals of
type `j`, is the law of the sum of independent offspring vectors, one for each individual.

Write `f s j = ∫ ∏ₗ s ₗ ^ x ₗ ∂(ν j)` for the offspring generating function
(`genFun ν : (ι → ℝ) → ι → ℝ`).

## Main results

* `integral_prod_pow_law`: the generating function of `Z_k` from one type-`i` ancestor is
  `(f^[k] s) i` on `[0, 1]^ι`.
* `law_real_zero`: `P(Z_k = 0) = (f^[k] 0) i`.
* `tendsto_law_real_zero`: `P(Z_k = 0)` increases to the extinction probability `q i`.
* `genFun_extinctionProb`, `extinctionProb_le_of_genFun_le`: `q` is a fixed point of `f` and lies
  below every `s ∈ [0, 1]^ι` with `f s ≤ s`, so it is the least fixed point of `f` in `[0, 1]^ι`
  (`isLeast_extinctionProb`).
* `lintegral_law`: the mean numbers of individuals of each type in generation `k` are the
  entries of the `k`-th power of the mean offspring matrix `M` (`meanMatrix`).

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer (1963), ch. II.
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer (1972), ch. V.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MathlibExt.Probability.MultitypeGaltonWatson

variable {ι : Type*} [Fintype ι]

/-- **Offspring of a multitype generation.** The law of the total offspring of a generation with
`z j` individuals of type `j`: the sum of independent offspring vectors, one for each individual
`p = ⟨j, l⟩` (`l < z j`), the one of an individual of type `j` with law `ν j`. -/
noncomputable def offspringSum (ν : ι → Measure (ι → ℕ)) (z : ι → ℕ) : Measure (ι → ℕ) :=
  (Measure.pi fun p : (Σ j, Fin (z j)) => ν p.1).map fun ω => ∑ p, ω p

/-- **Generation laws of a multitype Galton–Watson process.** The law of the generation vector
`Z_k` of the multitype Galton–Watson process with offspring laws `ν`, started from one individual
of type `i`: `Z_0 = e_i` and, given `Z_k = z`, `Z_{k+1}` has law `offspringSum ν z`. -/
noncomputable def law [DecidableEq ι] (ν : ι → Measure (ι → ℕ)) (i : ι) : ℕ → Measure (ι → ℕ)
  | 0 => Measure.dirac (Pi.single i 1)
  | k + 1 => (law ν i k).bind (offspringSum ν)

/-- **Multitype offspring generating function.** The offspring generating function
`f s j = ∫ ∏ₗ s ₗ ^ x ₗ ∂(ν j)` of a multitype Galton–Watson process. -/
noncomputable def genFun (ν : ι → Measure (ι → ℕ)) (s : ι → ℝ) (j : ι) : ℝ :=
  ∫ x, ∏ l, s l ^ x l ∂(ν j)

/-- **Extinction probabilities of a multitype Galton–Watson process.** The extinction probability
`q i = sup_k P(Z_k = 0)` of the process started from one individual of type `i`: the limit of the
probabilities `P(Z_k = 0)` that the process has died out by generation `k`, which increase with
`k` (`tendsto_law_real_zero`, `law_real_zero`, `monotone_iterate_genFun_zero`). -/
noncomputable def extinctionProb [DecidableEq ι] (ν : ι → Measure (ι → ℕ)) (i : ι) : ℝ :=
  ⨆ k, (law ν i k).real {0}

variable (ν : ι → Measure (ι → ℕ))

omit [Fintype ι] in
private lemma measurable_of_pi [Finite ι] {β : Type*} [MeasurableSpace β] (g : (ι → ℕ) → β) :
    Measurable g :=
  measurable_of_countable g

private lemma prod_pow_mem_Icc {s : ι → ℝ} (hs : s ∈ Icc (0 : ι → ℝ) 1) (x : ι → ℕ) :
    ∏ l, s l ^ x l ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun l _ => pow_nonneg (hs.1 l) _,
    Finset.prod_le_one₀ (fun l _ => pow_nonneg (hs.1 l) _)
      fun l _ => pow_le_one₀ (hs.1 l) (hs.2 l)⟩

omit [Fintype ι] in
private lemma integrable_of_mem_Icc [Finite ι] (μ : Measure (ι → ℕ)) [IsFiniteMeasure μ]
    {g : (ι → ℕ) → ℝ} (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) : Integrable g μ :=
  Integrable.of_bound (measurable_of_pi g).aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg x).1]; exact (hg x).2)

omit [Fintype ι] in
private lemma integral_mem_Icc [Finite ι] (μ : Measure (ι → ℕ)) [IsProbabilityMeasure μ]
    {g : (ι → ℕ) → ℝ} (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) : ∫ x, g x ∂μ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun x => (hg x).1, ?_⟩
  calc ∫ x, g x ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono (integrable_of_mem_Icc μ hg) (integrable_const 1) fun x => (hg x).2
    _ = 1 := by simp

-- For offspring laws `ν j` that are probability measures, the offspring generating function
-- maps `[0, 1]^ι` to `[0, 1]^ι`.
theorem genFun_mem_Icc [∀ j, IsProbabilityMeasure (ν j)] {s : ι → ℝ}
    (hs : s ∈ Icc (0 : ι → ℝ) 1) : genFun ν s ∈ Icc (0 : ι → ℝ) 1 :=
  ⟨fun j => (integral_mem_Icc (ν j) (prod_pow_mem_Icc hs)).1,
    fun j => (integral_mem_Icc (ν j) (prod_pow_mem_Icc hs)).2⟩

-- For offspring laws `ν j` that are probability measures, the offspring generating function is
-- monotone on `[0, 1]^ι`.
theorem genFun_mono [∀ j, IsProbabilityMeasure (ν j)] :
    MonotoneOn (genFun ν) (Icc (0 : ι → ℝ) 1) := by
  intro s hs t ht hst j
  exact integral_mono (integrable_of_mem_Icc _ (prod_pow_mem_Icc hs))
    (integrable_of_mem_Icc _ (prod_pow_mem_Icc ht))
    fun x => Finset.prod_le_prod₀ (fun l _ => pow_nonneg (hs.1 l) _)
      fun l _ => pow_le_pow_left₀ (hs.1 l) (hst l) _

-- For offspring laws `ν j` that are probability measures, the iterates `f^[k] s` of the
-- offspring generating function stay in `[0, 1]^ι` for `s ∈ [0, 1]^ι`.
theorem iterate_genFun_mem_Icc [∀ j, IsProbabilityMeasure (ν j)] (k : ℕ) {s : ι → ℝ}
    (hs : s ∈ Icc (0 : ι → ℝ) 1) : (genFun ν)^[k] s ∈ Icc (0 : ι → ℝ) 1 := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (genFun_mem_Icc ν hs)

/-! ### Generating functions of the generation laws -/

instance isProbabilityMeasure_offspringSum [∀ j, IsProbabilityMeasure (ν j)] (z : ι → ℕ) :
    IsProbabilityMeasure (offspringSum ν z) := by
  unfold offspringSum; infer_instance

instance isProbabilityMeasure_law [DecidableEq ι] [∀ j, IsProbabilityMeasure (ν j)] (i : ι)
    (k : ℕ) : IsProbabilityMeasure (law ν i k) := by
  induction k with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ k ih =>
    rw [law]
    exact isProbabilityMeasure_bind (measurable_of_pi _).aemeasurable
      (ae_of_all _ fun z => isProbabilityMeasure_offspringSum ν z)

-- For offspring laws `ν j` that are probability measures, the generating function of the total
-- offspring of a generation `z` is `∏ⱼ (f s j) ^ z j`, as the offspring vectors of its individuals
-- are independent (`offspringSum`).
theorem integral_prod_pow_offspringSum [∀ j, IsProbabilityMeasure (ν j)] (z : ι → ℕ)
    (s : ι → ℝ) :
    ∫ x, ∏ l, s l ^ x l ∂(offspringSum ν z) = ∏ j, genFun ν s j ^ z j := by
  rw [offspringSum, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_pi _).aestronglyMeasurable]
  have h : ∀ ω : (Σ j, Fin (z j)) → ι → ℕ,
      ∏ l, s l ^ (∑ p, ω p) l = ∏ p, ∏ l, s l ^ ω p l := by
    intro ω
    simp_rw [Finset.sum_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_comm
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (fun (p : Σ j, Fin (z j)) (x : ι → ℕ) => ∏ l, s l ^ x l),
    Fintype.prod_sigma]
  simp [genFun, Finset.prod_const]

omit [Fintype ι] in
private lemma integral_bind_of_mem_Icc [Finite ι] (m : Measure (ι → ℕ)) [IsFiniteMeasure m]
    (κ : (ι → ℕ) → Measure (ι → ℕ)) [∀ a, IsProbabilityMeasure (κ a)]
    {g : (ι → ℕ) → ℝ} (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    ∫ x, g x ∂(m.bind κ) = ∫ a, ∫ x, g x ∂(κ a) ∂m := by
  have hint : ∀ a, ∫ x, g x ∂(κ a) ∈ Icc (0 : ℝ) 1 := fun a => integral_mem_Icc (κ a) hg
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (hg x).1)
      (measurable_of_pi g).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun a => (hint a).1)
      (measurable_of_pi _).aestronglyMeasurable,
    Measure.lintegral_bind (measurable_of_pi κ).aemeasurable
      (measurable_of_pi _).aemeasurable]
  congr 1
  refine lintegral_congr fun a => ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (hg x).1)
      (measurable_of_pi g).aestronglyMeasurable, ENNReal.ofReal_toReal]
  refine ne_top_of_le_ne_top (measure_ne_top (κ a) univ) ?_
  calc ∫⁻ x, ENNReal.ofReal (g x) ∂(κ a) ≤ ∫⁻ _, 1 ∂(κ a) :=
        lintegral_mono fun x => ENNReal.ofReal_le_one.2 (hg x).2
    _ = κ a univ := lintegral_one

/-- **Generating function of a multitype generation.** For offspring laws `ν j` that are
probability measures, the generating function of the generation vector `Z_k` of the process
started from one individual of type `i` is `(f^[k] s) i` for `s ∈ [0, 1]^ι` (Harris 1963,
ch. II). -/
theorem integral_prod_pow_law [DecidableEq ι] [∀ j, IsProbabilityMeasure (ν j)] (i : ι) (k : ℕ)
    {s : ι → ℝ} (hs : s ∈ Icc (0 : ι → ℝ) 1) :
    ∫ x, ∏ l, s l ^ x l ∂(law ν i k) = (genFun ν)^[k] s i := by
  induction k generalizing s with
  | zero =>
    simp only [law, Function.iterate_zero, id_eq]
    rw [integral_dirac' _ _ (measurable_of_pi _).stronglyMeasurable]
    rw [Finset.prod_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
    simp
  | succ k ih =>
    rw [law, integral_bind_of_mem_Icc _ _ (prod_pow_mem_Icc hs), Function.iterate_succ_apply,
      ← ih (genFun_mem_Icc ν hs)]
    simp_rw [integral_prod_pow_offspringSum]

/-- **Multitype extinction by a given generation.** For offspring laws `ν j` that are probability
measures, the probability that the process started from one individual of type `i` has died out
by generation `k` is `P(Z_k = 0) = (f^[k] 0) i`. -/
theorem law_real_zero [DecidableEq ι] [∀ j, IsProbabilityMeasure (ν j)] (i : ι) (k : ℕ) :
    (law ν i k).real {0} = (genFun ν)^[k] 0 i := by
  rw [← integral_prod_pow_law ν i k ⟨le_rfl, zero_le_one⟩]
  have h : (fun x : ι → ℕ => ∏ l, (0 : ι → ℝ) l ^ x l) = ({0} : Set (ι → ℕ)).indicator 1 := by
    funext x
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
        by_contra! h; exact hx (funext h)
      rw [Set.indicator_of_notMem (by simpa using hx)]
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])
  rw [h, integral_indicator_one (measurableSet_singleton 0)]

/-! ### Extinction -/

/-- **Monotone multitype extinction iterates.** For offspring laws `ν j` that are probability
measures, the iterates `f^[k] 0` of the offspring generating function are non-decreasing in
`k`. -/
theorem monotone_iterate_genFun_zero [∀ j, IsProbabilityMeasure (ν j)] :
    Monotone fun k => (genFun ν)^[k] 0 := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact (genFun_mem_Icc ν ⟨le_rfl, zero_le_one⟩).1
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (k + 1)]
    exact genFun_mono ν (iterate_genFun_mem_Icc ν k ⟨le_rfl, zero_le_one⟩)
      (iterate_genFun_mem_Icc ν (k + 1) ⟨le_rfl, zero_le_one⟩) ih

private lemma extinctionProb_eq_iSup [DecidableEq ι] [∀ j, IsProbabilityMeasure (ν j)] (i : ι) :
    extinctionProb ν i = ⨆ k, (genFun ν)^[k] 0 i := by
  simp_rw [extinctionProb, law_real_zero ν i]

private lemma bddAbove_iterate [∀ j, IsProbabilityMeasure (ν j)] (i : ι) :
    BddAbove (range fun k => (genFun ν)^[k] 0 i) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact (iterate_genFun_mem_Icc ν k ⟨le_rfl, zero_le_one⟩).2 i⟩

/-- **Multitype extinction as a limit.** For offspring laws `ν j` that are probability measures,
`P(Z_k = 0)` tends to the extinction probability as `k → ∞`; it is non-decreasing in `k`
(`law_real_zero`, `monotone_iterate_genFun_zero`). -/
theorem tendsto_law_real_zero [DecidableEq ι] [∀ j, IsProbabilityMeasure (ν j)] (i : ι) :
    Tendsto (fun k => (law ν i k).real {0}) atTop (𝓝 (extinctionProb ν i)) := by
  simp_rw [law_real_zero ν i, extinctionProb_eq_iSup ν i]
  exact tendsto_atTop_ciSup (fun a b hab => monotone_iterate_genFun_zero ν hab i)
    (bddAbove_iterate ν i)

-- For offspring laws `ν j` that are probability measures, the extinction probabilities lie in
-- `[0, 1]^ι`.
theorem extinctionProb_mem_Icc [DecidableEq ι] [∀ j, IsProbabilityMeasure (ν j)] :
    extinctionProb ν ∈ Icc (0 : ι → ℝ) 1 := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [extinctionProb_eq_iSup]
    exact le_ciSup_of_le (bddAbove_iterate ν i) 0 (by simp)
  · rw [extinctionProb_eq_iSup]
    exact ciSup_le fun k => (iterate_genFun_mem_Icc ν k ⟨le_rfl, zero_le_one⟩).2 i

/-- **Comparison for multitype extinction probabilities.** For offspring laws `ν j` that are
probability measures, if `s ∈ [0, 1]^ι` and `f s ≤ s`, then the extinction probabilities satisfy
`q ≤ s`. -/
theorem extinctionProb_le_of_genFun_le [DecidableEq ι] [∀ j, IsProbabilityMeasure (ν j)] {s : ι → ℝ}
    (hs : s ∈ Icc (0 : ι → ℝ) 1) (hfs : genFun ν s ≤ s) : extinctionProb ν ≤ s := by
  have key : ∀ k, (genFun ν)^[k] 0 ≤ s := by
    intro k
    induction k with
    | zero => exact hs.1
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (genFun_mono ν (iterate_genFun_mem_Icc ν k ⟨le_rfl, zero_le_one⟩) hs ih).trans hfs
  intro i
  rw [extinctionProb_eq_iSup]
  exact ciSup_le fun k => key k i

private lemma tendsto_iterate [DecidableEq ι] [∀ j, IsProbabilityMeasure (ν j)] :
    Tendsto (fun k => (genFun ν)^[k] 0) atTop (𝓝 (extinctionProb ν)) := by
  rw [tendsto_pi_nhds]
  intro i
  have h := tendsto_law_real_zero ν i
  simp_rw [law_real_zero ν i] at h
  exact h

private lemma tendsto_genFun [∀ j, IsProbabilityMeasure (ν j)] {a : ℕ → ι → ℝ} {s : ι → ℝ}
    (ha : ∀ k, a k ∈ Icc (0 : ι → ℝ) 1) (h : Tendsto a atTop (𝓝 s)) :
    Tendsto (fun k => genFun ν (a k)) atTop (𝓝 (genFun ν s)) := by
  rw [tendsto_pi_nhds]
  intro j
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact fun _ => (measurable_of_pi _).aestronglyMeasurable
  · exact integrable_const 1
  · intro k
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (prod_pow_mem_Icc (ha k) x).1]
      exact (prod_pow_mem_Icc (ha k) x).2
  · refine ae_of_all _ fun x => ?_
    exact tendsto_finsetProd _ fun l _ => ((continuous_apply l).tendsto s |>.comp h).pow _

/-- **Multitype extinction probabilities are a fixed point.** For offspring laws `ν j` that are
probability measures, the extinction probabilities form a fixed point of the offspring generating
function. -/
theorem genFun_extinctionProb [DecidableEq ι] [∀ j, IsProbabilityMeasure (ν j)] :
    genFun ν (extinctionProb ν) = extinctionProb ν := by
  have h1 := tendsto_genFun ν (fun k => iterate_genFun_mem_Icc ν k ⟨le_rfl, zero_le_one⟩)
    (tendsto_iterate ν)
  have h2 : Tendsto (fun k => genFun ν ((genFun ν)^[k] 0)) atTop (𝓝 (extinctionProb ν)) := by
    simp_rw [← Function.iterate_succ_apply' (genFun ν)]
    exact (tendsto_iterate ν).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

/-- **Multitype extinction probabilities are the least fixed point.** For offspring laws `ν j` that
are probability measures, the extinction probabilities form the least fixed point of the offspring
generating function in `[0, 1]^ι` (Harris 1963, ch. II). -/
theorem isLeast_extinctionProb [DecidableEq ι] [∀ j, IsProbabilityMeasure (ν j)] :
    IsLeast {s | s ∈ Icc (0 : ι → ℝ) 1 ∧ genFun ν s = s} (extinctionProb ν) :=
  ⟨⟨extinctionProb_mem_Icc ν, genFun_extinctionProb ν⟩,
    fun _ hs => extinctionProb_le_of_genFun_le ν hs.1 hs.2.le⟩

/-! ### Mean generation sizes -/

/-- **Mean matrix of a multitype Galton–Watson process.** The mean offspring matrix
`M i j = E[x j]`, the mean number of type-`j` children of a type-`i` individual, in `[0, ∞]`. -/
noncomputable def meanMatrix (ν : ι → Measure (ι → ℕ)) : Matrix ι ι ℝ≥0∞ :=
  fun i j => ∫⁻ x, (x j : ℝ≥0∞) ∂(ν i)

-- For offspring laws `ν j` that are probability measures, the mean number of type-`j`
-- individuals in the total offspring of a generation `z` is `∑ₗ z l M l j`.
theorem lintegral_offspringSum [∀ j, IsProbabilityMeasure (ν j)] (z : ι → ℕ) (j : ι) :
    ∫⁻ x, (x j : ℝ≥0∞) ∂(offspringSum ν z) = ∑ l, (z l : ℝ≥0∞) * meanMatrix ν l j := by
  rw [offspringSum, lintegral_map (measurable_of_pi _) (measurable_of_countable _)]
  simp_rw [Finset.sum_apply, Nat.cast_sum]
  rw [lintegral_finsetSum _ fun p _ => measurable_of_countable _]
  have h : ∀ p : Σ l, Fin (z l), ∫⁻ ω, (ω p j : ℝ≥0∞) ∂(Measure.pi fun p : (Σ l, Fin (z l)) =>
      ν p.1) = meanMatrix ν p.1 j := fun p =>
    (measurePreserving_eval (fun p : (Σ l, Fin (z l)) => ν p.1) p).lintegral_comp
      (f := fun x : ι → ℕ => (x j : ℝ≥0∞)) (measurable_of_pi _)
  simp_rw [h, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Mean generation sizes of a multitype Galton–Watson process.** For offspring laws `ν j` that
are probability measures, the mean number of type-`j` individuals in generation `k` of the process
started from one individual of type `i` is `(M ^ k) i j`. -/
theorem lintegral_law [DecidableEq ι] [∀ j, IsProbabilityMeasure (ν j)] (i : ι) (k : ℕ)
    (j : ι) : ∫⁻ x, (x j : ℝ≥0∞) ∂(law ν i k) = (meanMatrix ν ^ k) i j := by
  induction k generalizing j with
  | zero =>
    simp only [law, pow_zero]
    rw [lintegral_dirac, Matrix.one_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  | succ k ih =>
    rw [law, Measure.lintegral_bind (measurable_of_pi _).aemeasurable
      (measurable_of_pi _).aemeasurable, pow_succ, Matrix.mul_apply]
    simp_rw [lintegral_offspringSum]
    rw [lintegral_finsetSum _ fun l _ => measurable_of_countable _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [lintegral_mul_const _ (measurable_of_countable _), ih]

end MathlibExt.Probability.MultitypeGaltonWatson
