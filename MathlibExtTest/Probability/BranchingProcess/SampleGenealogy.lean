/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.SampleGenealogy

/-! Tests for the coalescent tree of a sample: the ancestral partition of an explicit sample, the
sample tree probability at the founding population and for a population too small to sample,
the block counts of the extreme partitions, Johnston's expression for a single time, and, for
the process with all rates zero, each ingredient of Johnston's expression and the expression
itself at `r = 1`. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

namespace MathlibExtTest.Probability.BranchingProcess.SampleGenealogy

open ProbabilityTheory.SizeDependentBranching

/-- The population `{[0], [1]}` and a sample of three of its descendants: `[0, 0]` and `[0, 1]`
descend from `[0]`, `[1]` from itself. -/
def pop : Finset (List ℕ) := {[0], [1]}

/-- The sample `([0, 0], [0, 1], [1])`. -/
def sample : Fin 3 → List ℕ := ![[0, 0], [0, 1], [1]]

theorem unique_ancestor : ∀ i, ∃! u, u ∈ pop ∧ u <+: sample i := by
  intro i
  fin_cases i
  · refine ⟨[0], ⟨by decide, by decide⟩, fun u ⟨hu, hpre⟩ ↦ ?_⟩
    simp only [pop, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · rfl
    · exact absurd hpre (by decide)
  · refine ⟨[0], ⟨by decide, by decide⟩, fun u ⟨hu, hpre⟩ ↦ ?_⟩
    simp only [pop, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · rfl
    · exact absurd hpre (by decide)
  · refine ⟨[1], ⟨by decide, by decide⟩, fun u ⟨hu, hpre⟩ ↦ ?_⟩
    simp only [pop, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact absurd hpre (by decide)
    · rfl

/-- `[0, 0]` and `[0, 1]` are in the same block: they descend from `[0]`. -/
example : (1 : Fin 3) ∈ (ancestralPartition pop sample).part 0 := by
  rw [mem_part_ancestralPartition_iff_of_unique unique_ancestor]
  exact ⟨[0], by decide, by decide, by decide⟩

/-- `[0, 0]` and `[1]` are not: they have no common ancestor in `{[0], [1]}`. -/
example : (2 : Fin 3) ∉ (ancestralPartition pop sample).part 0 := by
  rw [mem_part_ancestralPartition_iff_of_unique unique_ancestor]
  show ¬ ∃ u ∈ pop, u <+: sample 0 ∧ u <+: sample 2
  decide

/-- At the founding population the ancestral partition of every sample is the top partition (one
block when the sample is nonempty), so for a single time `0` at which the population is `{[]}`,
and at least `m` individuals alive at time `T`, the sample tree probability of the top partition
is `1`. -/
example {m : ℕ} (𝒩 : ℝ≥0 → Finset (List ℕ)) (T : ℝ≥0) (h0 : 𝒩 0 = {[]})
    (hm : m ≤ (𝒩 T).card) :
    sampleTreeProb (m := m) (r := 0) 𝒩 T (fun _ ↦ 0) (fun _ ↦ ⊤) = 1 := by
  have hne : Nonempty (Fin m ↪ 𝒩 T) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  have hcard : (Nat.card (Fin m ↪ 𝒩 T) : ℝ) ≠ 0 := by
    have : 0 < Nat.card (Fin m ↪ 𝒩 T) := Nat.card_pos
    exact_mod_cast this.ne'
  rw [sampleTreeProb, div_eq_one_iff_eq hcard]
  congr 1
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ ?_)]
  intro k
  rw [h0, ancestralPartition_root]

/-- With fewer than `m` individuals alive there is no sample. -/
example (𝒩 : ℝ≥0 → Finset (List ℕ)) (T : ℝ≥0) (t : Fin 2 → ℝ≥0)
    (γ : Fin 2 → Finpartition (Finset.univ : Finset (Fin 3))) (h : 𝒩 T = {[], [0]}) :
    sampleTreeProb 𝒩 T t γ = 0 :=
  sampleTreeProb_of_lt 𝒩 T t γ (by simp [h])

/-- Every one of the `m` singletons of the finest partition lies in the whole set. -/
example (m : ℕ) : blockCount (⊥ : Finpartition (Finset.univ : Finset (Fin m))) Finset.univ = m := by
  simp [blockCount]

/-- The partition with one block has one block. -/
example : blockCount (⊤ : Finpartition (Finset.univ : Finset (Fin 3))) Finset.univ = 1 := by
  have : (⊤ : Finpartition (Finset.univ : Finset (Fin 3))).parts = {Finset.univ} := by
    refine Finset.Subset.antisymm (Finpartition.parts_top_subset _) ?_
    rw [Finset.singleton_subset_iff]
    obtain ⟨b, hb⟩ := (⊤ : Finpartition (Finset.univ : Finset (Fin 3))).parts_nonempty
      Finset.univ_nonempty.ne_empty
    have := Finpartition.parts_top_subset _ hb
    rw [Finset.mem_singleton] at this
    exact this ▸ hb
  simp [blockCount, this]

/-- For `m ≥ 1`, the single time `0` and the partition with one block, Johnston's expression is
`(-1)^m / (1 - ψ(∞)) ∫_0^∞ v^{m-1} / (m-1)! ψ^{(m)}(v) dv`. -/
example (rate : ℕ → ℝ≥0) {m : ℕ} (hm : 0 < m) :
    limitTreeProb rate (r := 0) (fun _ ↦ 0)
        (fun _ ↦ (⊤ : Finpartition (Finset.univ : Finset (Fin m)))) =
      (-1) ^ m / (1 - laplaceLimitAtTop rate) *
        ∫ v in Set.Ioi (0 : ℝ), v ^ (m - 1) / (m - 1).factorial *
          iteratedDeriv m (laplaceLimit rate) v := by
  have hne : (Finset.univ : Finset (Fin m)) ≠ ⊥ := by
    rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
    exact Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩
  have : (⊤ : Finpartition (Finset.univ : Finset (Fin m))).parts = {Finset.univ} := by
    refine Finset.Subset.antisymm (Finpartition.parts_top_subset _) ?_
    rw [Finset.singleton_subset_iff]
    obtain ⟨b, hb⟩ := (⊤ : Finpartition (Finset.univ : Finset (Fin m))).parts_nonempty hne
    have := Finpartition.parts_top_subset _ hb
    rw [Finset.mem_singleton] at this
    exact this ▸ hb
  simp [limitTreeProb, this]

/-! ### All rates zero

With all rates zero the founding individual is never replaced, so, almost surely, the size is `1`
at every time, the limit `W` is `1`, its Laplace transform is `ψ(v) = e^{-v}`, `ψ(∞) = 0` and
`H_t(s) = s`. These values test each ingredient of Johnston's expression, and the expression
itself at `r = 1`, against values computed by hand. -/

/-- No population is active when every rate is zero, so every step keeps every population. -/
theorem jumpPMF_zero (A : Finset (List ℕ)) :
    jumpPMF (fun _ ↦ (0 : ℕ → ℝ≥0)) A = PMF.pure A :=
  jumpPMF_of_not_isActive fun h ↦ h.2.1 (by simp [eventRate])

/-- With all rates zero, almost surely every step keeps the founding population `{[]}`. -/
theorem ae_steps_root :
    ∀ᵐ ω ∂(stepLaw fun _ ↦ (0 : ℕ → ℝ≥0)), ∀ k, (ω k).1 {[]} = {[]} := by
  rw [ae_all_iff]
  intro k
  have hmp : MeasurePreserving (fun ω : Steps ↦ (ω k).1 {[]}) (stepLaw fun _ ↦ 0)
      (jumpPMF (fun _ ↦ (0 : ℕ → ℝ≥0)) {[]}).toMeasure := by
    have h1 := measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ JumpHold.stepMeasure (jumpPMF fun _ ↦ (0 : ℕ → ℝ≥0))) k
    have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) one_pos
    have h2 := measurePreserving_fst (μ := Measure.infinitePi fun x ↦
      (jumpPMF (fun _ ↦ (0 : ℕ → ℝ≥0)) x).toMeasure) (ν := ProbabilityTheory.expMeasure 1)
    have h3 := measurePreserving_eval_infinitePi
      (fun x ↦ (jumpPMF (fun _ ↦ (0 : ℕ → ℝ≥0)) x).toMeasure) ({[]} : Finset (List ℕ))
    exact h3.comp (h2.comp h1)
  have hae : ∀ᵐ B ∂(jumpPMF (fun _ ↦ (0 : ℕ → ℝ≥0)) {[]}).toMeasure, B = {[]} := by
    rw [jumpPMF_zero, PMF.toMeasure_pure]
    exact (ae_dirac_iff (measurableSet_singleton _)).2 rfl
  exact hmp.quasiMeasurePreserving.ae hae

/-- Along steps whose random maps all keep `{[]}`, the state after any number of jumps from `{[]}`,
at any time `s` and for any holding rates `q`, is `{[]}`. -/
theorem stateAt_root {q : Finset (List ℕ) → ℝ} :
    ∀ (n : ℕ) (ω : Steps), (∀ k, (ω k).1 {[]} = {[]}) → ∀ s : ℝ,
      JumpHold.stateAt q n {[]} s ω = {[]} := by
  intro n
  induction n with
  | zero => intro ω _ s; rfl
  | succ n ih =>
    intro ω hω s
    simp only [JumpHold.stateAt]
    split_ifs
    · rfl
    · rw [hω 0]
      exact ih _ (fun k ↦ hω (1 + k)) _

/-- Along steps whose random maps all keep `{[]}`, the population with all rates zero is the
founding individual `{[]}` at every time. -/
theorem population_zero {ω : Steps} (hω : ∀ k, (ω k).1 {[]} = {[]}) (t : ℝ≥0) :
    population (fun _ ↦ (0 : ℕ → ℝ≥0)) ω t = {[]} := by
  rw [population, JumpHold.path]
  split_ifs
  · exact stateAt_root _ ω hω _
  · rfl

/-- The growth rate of the zero rates is `0`. -/
theorem growthRate_zero : growthRate 0 = 0 := by simp [growthRate]

/-- With all rates zero, the limit `W` is `1` almost surely. -/
theorem ae_martingaleLimit_zero :
    ∀ᵐ ω ∂(stepLaw fun _ ↦ (0 : ℕ → ℝ≥0)), martingaleLimit 0 ω = 1 := by
  filter_upwards [ae_steps_root] with ω hω
  have : (fun t : ℝ≥0 ↦ Real.exp (-(growthRate 0 * t)) * size (fun _ ↦ 0) ω t) = fun _ ↦ 1 := by
    funext t
    simp [growthRate_zero, size, population_zero hω]
  rw [martingaleLimit, this]
  exact tendsto_const_nhds.limUnder_eq

/-- With all rates zero, the Laplace transform of `W` is `ψ(v) = e^{-v}`. -/
theorem laplaceLimit_zero : laplaceLimit 0 = fun v ↦ Real.exp (-v) := by
  funext v
  rw [laplaceLimit, ProbabilityTheory.mgf]
  rw [integral_congr_ae (ae_martingaleLimit_zero.mono fun ω hω ↦ by
    simp only [hω, mul_one] : (fun ω ↦ Real.exp (-v * martingaleLimit 0 ω)) =ᵐ[_]
      fun _ ↦ Real.exp (-v))]
  simp

/-- With all rates zero, `ψ(∞) = 0`. -/
theorem laplaceLimitAtTop_zero : laplaceLimitAtTop 0 = 0 := by
  rw [laplaceLimitAtTop, laplaceLimit_zero]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.limUnder_eq

/-- With all rates zero, the size is `1` at every time, so `H_t(s) = s`. -/
theorem sizePGF_zero (t : ℝ≥0) : sizePGF 0 t = fun s ↦ s := by
  funext s
  rw [sizePGF, MathlibExt.Probability.pgf_def]
  rw [integral_congr_ae (ae_steps_root.mono fun ω hω ↦ by
    simp only [size, population_zero hω, Finset.card_singleton, pow_one] :
      (fun ω ↦ s ^ size (fun _ ↦ (0 : ℕ → ℝ≥0)) ω t) =ᵐ[_] fun _ ↦ s)]
  simp


/-- For `m ≥ 1`, the top partition of `Fin m` has the single block `Fin m`. -/
theorem parts_top {m : ℕ} (hm : 0 < m) :
    (⊤ : Finpartition (Finset.univ : Finset (Fin m))).parts = {Finset.univ} := by
  have hne : (Finset.univ : Finset (Fin m)) ≠ ⊥ := by
    rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
    exact Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩
  refine Finset.Subset.antisymm (Finpartition.parts_top_subset _) ?_
  rw [Finset.singleton_subset_iff]
  obtain ⟨b, hb⟩ := (⊤ : Finpartition (Finset.univ : Finset (Fin m))).parts_nonempty hne
  have := Finpartition.parts_top_subset _ hb
  rw [Finset.mem_singleton] at this
  exact this ▸ hb

/-- The first derivative of `v ↦ e^{-v}` is `-e^{-v}`. -/
theorem iteratedDeriv_one_exp_neg (v : ℝ) :
    iteratedDeriv 1 (fun v ↦ Real.exp (-v)) v = -Real.exp (-v) := by
  rw [iteratedDeriv_one]
  have := ((Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)).deriv
  simpa [Function.comp_def] using this

/-- With all rates zero and one sampled individual, Johnston's expression gives probability `1`
to the one-block partition at a positive time `t 1`. -/
example (t : Fin 2 → ℝ≥0) :
    limitTreeProb 0 (m := 1) (r := 1) t (fun _ ↦ ⊤) = 1 := by
  have hp := parts_top (m := 1) one_pos
  have hb : blockCount (⊤ : Finpartition (Finset.univ : Finset (Fin 1))) Finset.univ = 1 := by
    rw [blockCount, hp, Finset.filter_singleton, ite_eq_left subset_rfl, Finset.card_singleton]
  simp only [limitTreeProb, laplaceLimit_zero, laplaceLimitAtTop_zero, sizePGF_zero,
    growthRate_zero, hp, hb, Finset.prod_singleton, Fin.prod_univ_one, Finset.card_univ,
    Fintype.card_fin, iteratedDeriv_one_exp_neg, iteratedDeriv_one, deriv_id'', mul_zero, zero_mul,
    neg_zero, Real.exp_zero, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul, sub_zero, integral_neg, integral_exp_neg_Ioi_zero]
  norm_num

/-- The second derivative of `v ↦ e^{-v}` is `e^{-v}`. -/
theorem iteratedDeriv_two_exp_neg (v : ℝ) :
    iteratedDeriv 2 (fun v ↦ Real.exp (-v)) v = Real.exp (-v) := by
  rw [iteratedDeriv_succ, funext iteratedDeriv_one_exp_neg]
  have := (((Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)).neg).deriv
  simpa [Function.comp_def] using this

/-- `∫_0^∞ v e^{-v} dv = Γ(2) = 1`. -/
theorem integral_mul_exp_neg : ∫ v in Set.Ioi (0 : ℝ), v * Real.exp (-v) = 1 := by
  have h := Real.Gamma_eq_integral (s := 2) two_pos
  rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial] at h
  norm_num at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  simp [mul_comm]

/-- With all rates zero and two sampled individuals, Johnston's expression gives probability `1`
to the one-block partition at a positive time `t 1`. -/
example (t : Fin 2 → ℝ≥0) :
    limitTreeProb 0 (m := 2) (r := 1) t (fun _ ↦ ⊤) = 1 := by
  have hp := parts_top (m := 2) two_pos
  have hb : blockCount (⊤ : Finpartition (Finset.univ : Finset (Fin 2))) Finset.univ = 1 := by
    rw [blockCount, hp, Finset.filter_singleton, ite_eq_left subset_rfl, Finset.card_singleton]
  simp only [limitTreeProb, laplaceLimit_zero, laplaceLimitAtTop_zero, sizePGF_zero,
    growthRate_zero, hp, hb, Finset.prod_singleton, Fin.prod_univ_one, Finset.card_univ,
    Fintype.card_fin, iteratedDeriv_two_exp_neg, iteratedDeriv_one, deriv_id'', mul_zero,
    zero_mul, neg_zero, Real.exp_zero, Nat.add_one_sub_one, pow_one, Nat.factorial_one,
    Nat.cast_one, div_one, mul_one, one_mul, sub_zero, integral_mul_exp_neg]
  norm_num

/-- With all rates zero, Johnston's expression gives probability `0` to two sampled individuals
splitting by a positive time `t 1`: the second derivative of `H_t(s) = s` vanishes. -/
example (t : Fin 2 → ℝ≥0) :
    limitTreeProb 0 (m := 2) (r := 1) t ![⊤, ⊥] = 0 := by
  have hp := parts_top (m := 2) two_pos
  have hb : blockCount (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) Finset.univ = 2 := by
    simp [blockCount]
  have h2 : iteratedDeriv 2 (fun s : ℝ ↦ s) = fun _ ↦ 0 := by
    funext x
    simp [iteratedDeriv_succ]
  simp [limitTreeProb, sizePGF_zero, hp, hb, h2]

end MathlibExtTest.Probability.BranchingProcess.SampleGenealogy
