/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB.RegretBound
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Uniform exploration with a fixed recommendation budget

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms* (2020), Algorithm 20,
Theorem 33.1 and §33.3, [authors' edition](https://tor-lattimore.com/downloads/book/book.pdf).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/-- **Balanced exploration counts.** With $k$ arms numbered from $0$ to $k-1$, after $n$ pulls
in cyclic order beginning at arm $0$, arm $i$ has $\lfloor n/k\rfloor$ observations and one extra
if $i<n\bmod k$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Algorithm 20 (cyclic allocation,
up to a cyclic relabeling of the arms). -/
def uniformPulls (n : ℕ) (i : Fin k) : ℕ := n / k + if i.val < n % k then 1 else 0

private theorem uniformPulls_succ [NeZero k] (n : ℕ) (i : Fin k) :
    uniformPulls (n + 1) i = uniformPulls n i + if n % k = i.val then 1 else 0 := by
  have hk := NeZero.pos k
  have hn := Nat.mod_lt n hk
  have hi := i.isLt
  have hm : (n + 1) % k = (n % k + 1) % k := (Nat.mod_add_mod _ _ _).symm
  by_cases h : n % k + 1 = k
  · have h0 : (n + 1) % k = 0 := by rw [hm, h, Nat.mod_self]
    simp only [uniformPulls, h0, Nat.succ_div_of_mod_eq_zero h0]
    split_ifs <;> omega
  · have h1 : n % k + 1 < k := by omega
    rw [Nat.mod_eq_of_lt h1] at hm
    have hne : (n + 1) % k ≠ 0 := by omega
    simp only [uniformPulls, Nat.succ_div_of_mod_ne_zero hne, hm]
    split_ifs <;> omega

/-- **Counts on a cyclic run.** For any reward stacks and positive number $k$ of arms, the
history that plays $t\bmod k$ at each zero-based round $t<n$ has the balanced count for each arm.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Algorithm 20. -/
theorem pullCount_uniformRun [NeZero k] (X : ℕ → Fin k → ℝ) (i : Fin k) (n : ℕ) :
    pullCount i (detRun (fun t _ ↦ ⟨t % k, Nat.mod_lt _ (NeZero.pos k)⟩) X n) =
      uniformPulls n i := by
  induction n with
  | zero => simp [detRun, pullCount, uniformPulls]
  | succ n ih =>
    rw [detRun_succ, pullCount_snoc, ih, uniformPulls_succ]
    simp [Fin.ext_iff]

private noncomputable abbrev stackMean (i : Fin k) (n : ℕ) (X : ℕ → Fin k → ℝ) :=
  UCB.empMean (fun m ↦ X m i) n

/-- **Fixed-budget empirical recommendation.** For $k\ge1$ arms, take the first $n$ rewards in
cyclic allocation starting at arm $0$ from the independent arm stacks. Recommend the least arm
maximizing its own empirical mean. When an arm has no observation its score is $0$.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Algorithm 20. The source does not
prescribe the least-index tie rule. -/
noncomputable def uniformRecommendation [NeZero k] (n : ℕ) (X : ℕ → Fin k → ℝ) : Fin k :=
  ((List.finRange k).argmax fun i ↦ UCB.empMean (fun m ↦ X m i) (uniformPulls n i)).getD 0

private theorem argmax_some [NeZero k] (f : Fin k → ℝ) : ∃ i, (List.finRange k).argmax f = some i :=
  Option.ne_none_iff_exists'.mp fun h ↦ by
    rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h
    exact NeZero.ne k h

private theorem score_le_recommended [NeZero k] (n : ℕ) (X : ℕ → Fin k → ℝ) (a : Fin k) :
    stackMean a (uniformPulls n a) X ≤
      stackMean (uniformRecommendation n X) (uniformPulls n (uniformRecommendation n X)) X := by
  let f := fun i : Fin k ↦ stackMean i (uniformPulls n i) X
  obtain ⟨i, hi⟩ := argmax_some f
  change f a ≤ f (((List.finRange k).argmax f).getD 0)
  rw [hi, Option.getD_some]
  exact List.le_of_mem_argmax (List.mem_finRange a) hi

private theorem measurable_recommendation [NeZero k] (n : ℕ) :
    Measurable (uniformRecommendation (k := k) n) := by
  let f := fun (X : ℕ → Fin k → ℝ) (i : Fin k) ↦ stackMean i (uniformPulls n i) X
  have hf (i : Fin k) : Measurable fun X ↦ f X i := UCB.measurable_empMean_entry _ _
  refine measurable_to_countable' fun i ↦ ?_
  have eqs : uniformRecommendation n ⁻¹' {i} = {X | (∀ a, f X a ≤ f X i) ∧
      ∀ a, f X i ≤ f X a → (List.finRange k).idxOf i ≤ (List.finRange k).idxOf a} := by
    ext X
    obtain ⟨j, hj⟩ := argmax_some (f X)
    change ((List.finRange k).argmax (f X)).getD 0 = i ↔ _
    rw [hj, Option.getD_some]
    constructor
    · rintro rfl
      obtain ⟨-, h, h'⟩ := List.argmax_eq_some_iff.mp hj
      exact ⟨fun a ↦ h a (List.mem_finRange a), fun a ↦ h' a (List.mem_finRange a)⟩
    · rintro ⟨h, h'⟩
      have ht := List.argmax_eq_some_iff.mpr ⟨List.mem_finRange i, fun a _ ↦ h a,
        fun a _ ↦ h' a⟩
      exact Option.some.inj (hj.symm.trans ht)
  rw [eqs]
  refine measurableSet_setOfPred.mpr <| Measurable.and (Measurable.forall fun a ↦ ?_)
    (Measurable.forall fun a ↦ Measurable.imp ?_ measurable_const)
  · exact measurableSet_setOfPred.mp (measurableSet_le (hf a) (hf i))
  · exact measurableSet_setOfPred.mp (measurableSet_le (hf i) (hf a))

variable {ν : StochasticBandit k}

private theorem indep_stackMeans {a b : Fin k} (hab : a ≠ b) (s t : ℕ) :
    IndepFun (stackMean a s) (stackMean b t) (UCB.stackLaw ν) := by
  let B (i : Fin k) : Set (ℕ × Fin k) := {p | p.2 = i}
  have hd : Disjoint (B a) (B b) := Set.disjoint_left.mpr fun p ha hb ↦ hab (ha.symm.trans hb)
  have H := (iIndepFun_stack ν).indepFun_set (B a) (B b) hd
    (fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  let readBlock (i : Fin k) (u : ℕ) (v : B i → ℝ) :=
    UCB.empMean (fun m ↦ v ⟨(m, i), rfl⟩) u
  have hm (i : Fin k) (u : ℕ) : Measurable (readBlock i u) :=
    (Finset.measurable_sum _ fun m _ ↦ measurable_pi_apply (⟨(m, i), rfl⟩ : B i)).div_const _
  exact H.comp (hm a s) (hm b t)

private theorem mean_stackMean {c : ℝ≥0}
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) c (ν.law i))
    (i : Fin k) {s : ℕ} (hs : 0 < s) :
    ∫ X, stackMean i s X ∂UCB.stackLaw ν = ν.mean i := by
  have hi (m : ℕ) : Integrable (fun X : ℕ → Fin k → ℝ ↦ X m i) (UCB.stackLaw ν) := by
    have h := (UCB.hasSubgaussianMGF_entry_sub hν m i).integrable
    have h' : Integrable (fun X : ℕ → Fin k → ℝ ↦ (X m i - ν.mean i) + ν.mean i)
        (UCB.stackLaw ν) := h.add (integrable_const _)
    exact h'.congr (ae_of_all _ fun X ↦ sub_add_cancel _ _)
  have he (m : ℕ) : (∫ X, X m i ∂UCB.stackLaw ν) = ν.mean i := by
    have hm : Measurable fun X : ℕ → Fin k → ℝ ↦ X m i :=
      (measurable_pi_apply i).comp (measurable_pi_apply m)
    have e := integral_map (μ := UCB.stackLaw ν) hm.aemeasurable
      (f := fun r : ℝ ↦ r) measurable_id.aestronglyMeasurable
    rw [map_stack_apply] at e
    exact e.symm
  simp only [stackMean, UCB.empMean, integral_div, integral_finsetSum _ (fun m _ ↦ hi m), he,
    sum_const, card_range, nsmul_eq_mul]
  field_simp

private theorem subGaussian_stackMean {c : ℝ≥0}
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) c (ν.law i))
    (i : Fin k) {s : ℕ} (hs : 0 < s) :
    HasSubgaussianMGF (fun X ↦ stackMean i s X - ν.mean i) (c / s) (UCB.stackLaw ν) := by
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (UCB.iIndepFun_entry_sub ν i (ν.mean i))
    (s := range s) (fun m _ ↦ UCB.hasSubgaussianMGF_entry_sub hν m i)
  have h := hsum.const_mul (s : ℝ)⁻¹
  convert h using 1
  · funext X
    simp only [stackMean, UCB.empMean, UCB.sum_range_sub]
    field_simp [hs.ne']
  · apply NNReal.eq
    change (c : ℝ) / s = (s : ℝ)⁻¹ ^ 2 * ((∑ _m ∈ range s, c : ℝ≥0) : ℝ)
    simp only [sum_const, card_range, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    field_simp [hs.ne']

private theorem comparison [NeZero k]
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) 1 (ν.law i))
    {n : ℕ} (hn : k ≤ n) {i : Fin k} (hgap : 0 < ν.maxMean - ν.mean i) :
    (UCB.stackLaw ν).real {X | uniformRecommendation n X = i} ≤
      Real.exp (-((n / k : ℕ) : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4) := by
  obtain ⟨a, ha⟩ := ν.exists_mean_eq_maxMean
  have hai : a ≠ i := by rintro rfl; linarith
  let m := n / k
  let N := fun j : Fin k ↦ uniformPulls n j
  have hm : 0 < m := Nat.div_pos hn (NeZero.pos k)
  have hN (j : Fin k) : m ≤ N j := Nat.le_add_right _ _
  have hpos (j : Fin k) : 0 < N j := hm.trans_le (hN j)
  have hmg (j : Fin k) := subGaussian_stackMean hν j (hpos j)
  have he (j : Fin k) := mean_stackMean hν j (hpos j)
  have H := HasSubgaussianMGF.measureReal_le_le_exp (μ := UCB.stackLaw ν)
    (X := stackMean a (N a)) (Y := stackMean i (N i))
    (cX := 1 / (N a : ℝ≥0)) (cY := 1 / (N i : ℝ≥0))
    (by rw [he]; exact hmg a) (by rw [he]; exact hmg i) (indep_stackMeans hai _ _)
    (by rw [he, he, ha]; exact ν.mean_le_maxMean _)
  rw [he, he, ha] at H
  refine (measureReal_mono (s₁ := {X | uniformRecommendation n X = i})
    (s₂ := {X | stackMean a (N a) X ≤ stackMean i (N i) X}) ?_).trans (H.trans ?_)
  · intro X hX
    change uniformRecommendation n X = i at hX
    simpa [hX, N] using score_le_recommended n X a
  · apply Real.exp_le_exp.mpr
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hp (j : Fin k) : (0 : ℝ) < N j := by exact_mod_cast hpos j
    have hrec (j : Fin k) : 1 / (N j : ℝ) ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le hm' (by exact_mod_cast hN j)
    push_cast
    rw [show (ν.mean i - ν.maxMean) ^ 2 = (ν.maxMean - ν.mean i) ^ 2 by ring]
    change -_ / (2 * (1 / (N a : ℝ) + 1 / (N i : ℝ))) ≤ -(m : ℝ) * _ / 4
    have hden : 2 * (1 / (N a : ℝ) + 1 / (N i : ℝ)) ≤ 4 / (m : ℝ) := by
      calc
        _ ≤ 2 * (1 / (m : ℝ) + 1 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hrec a) (hrec i)) zero_le_two
        _ = _ := by ring
    calc
      _ ≤ -((ν.maxMean - ν.mean i) ^ 2) / (4 / (m : ℝ)) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num)
          (add_pos (one_div_pos.mpr (hp a)) (one_div_pos.mpr (hp i)))) hden
      _ = _ := by field_simp [hm'.ne']

/-- **Probability of a suboptimal fixed-budget recommendation.** Suppose each centered arm reward
is $1$-sub-Gaussian and $n\ge k\ge1$. After $n$ cyclic pulls, let $J$ be the least empirical
maximizer, $\mu_i$ the arm means, $\mu_*=\max_i\mu_i$, and $\Delta_i=\mu_*-\mu_i$. Then
$\Pr(\Delta_J>0)\le\sum_{i:\Delta_i>0}\exp(-\lfloor n/k\rfloor\Delta_i^2/4)$.
No uniqueness of the best mean is required.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, §33.3 (uniform exploration). -/
theorem measureReal_uniformRecommendation_suboptimal [NeZero k]
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) 1 (ν.law i))
    {n : ℕ} (hn : k ≤ n) :
    (UCB.stackLaw ν).real {X | 0 < ν.maxMean - ν.mean (uniformRecommendation n X)} ≤
      ∑ i ∈ univ.filter (fun i ↦ 0 < ν.maxMean - ν.mean i),
        Real.exp (-((n / k : ℕ) : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4) := by
  classical
  let S := univ.filter fun i ↦ 0 < ν.maxMean - ν.mean i
  let E := fun i : Fin k ↦ {X | uniformRecommendation n X = i}
  refine (measureReal_mono (s₂ := ⋃ i ∈ S, E i) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le S E).trans (sum_le_sum fun i hi ↦ ?_))
  · intro X hX
    exact Set.mem_iUnion₂.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, hX⟩, rfl⟩
  · exact comparison hν hn (mem_filter.mp hi).2

/-- **Simple regret of a fixed-budget uniform experiment.** Suppose centered rewards are
$1$-sub-Gaussian for every arm, and $n\ge k\ge1$. After $n$ cyclic pulls let $J$ denote the least
empirical maximizer and $\Delta_i=\max_j\mu_j-\mu_i$ the gap in arm means. For every $x\ge0$,

$$\mathbb E\Delta_J\le x+\sum_{i:\Delta_i>x}\Delta_i\exp(-\lfloor n/k\rfloor\Delta_i^2/4).$$

The expectation is over the independent arm reward stacks, including the partially completed cycle.

Source: T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Theorem 33.1 (before minimization
over the cutoff). -/
theorem integral_gap_uniformRecommendation_le [NeZero k]
    (hν : ∀ i, HasSubgaussianMGF (fun r ↦ r - ν.mean i) 1 (ν.law i))
    {n : ℕ} (hn : k ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ∫ X, ν.maxMean - ν.mean (uniformRecommendation n X) ∂UCB.stackLaw ν ≤
      x + ∑ i ∈ univ.filter (fun i ↦ x < ν.maxMean - ν.mean i),
        (ν.maxMean - ν.mean i) *
          Real.exp (-((n / k : ℕ) : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4) := by
  classical
  let gap := fun i ↦ ν.maxMean - ν.mean i
  let P := (UCB.stackLaw ν).map (uniformRecommendation n)
  have hJ := measurable_recommendation (k := k) n
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).2
    inferInstance
  have hP (i : Fin k) : P.real {i} = (UCB.stackLaw ν).real {X | uniformRecommendation n X = i} :=
    congrArg ENNReal.toReal (Measure.map_apply hJ (measurableSet_singleton i))
  have hsum : ∑ i : Fin k, P.real {i} = 1 := by simp
  change (∫ X, gap (uniformRecommendation n X) ∂UCB.stackLaw ν) ≤ _
  rw [← integral_map hJ.aemeasurable (measurable_of_finite gap).aestronglyMeasurable]
  change (∫ i, gap i ∂P) ≤ _
  rw [integral_fintype Integrable.of_finite, sum_filter]
  calc
    _ ≤ ∑ i, (P.real {i} * x + if x < gap i then gap i *
        Real.exp (-((n / k : ℕ) : ℝ) * (gap i) ^ 2 / 4) else 0) := by
      apply sum_le_sum
      intro i _
      change P.real {i} * gap i ≤ _
      by_cases hg : x < gap i
      · rw [ite_eq_left hg]
        have hp := comparison hν hn (hx.trans_lt hg)
        rw [← hP i] at hp
        nlinarith [mul_le_mul_of_nonneg_left hp (hx.trans hg.le),
          mul_nonneg (measureReal_nonneg : 0 ≤ P.real {i}) hx]
      · simp only [ite_eq_right hg, add_zero]
        exact mul_le_mul_of_nonneg_left (le_of_not_gt hg) measureReal_nonneg
    _ = _ := by rw [sum_add_distrib, ← sum_mul, hsum, one_mul]

end Cslib.MachineLearning.Bandit
