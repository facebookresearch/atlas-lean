/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.IBDSharedEndpoints
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for shared recombination endpoints in coalescent IBD simulation

Each part of `shared_recombination_endpoints` is applied to a concrete model, so its hypotheses
are satisfiable: products of exponential laws for the crossover distances and the branch
endpoints, the canonical Kingman holding times `KingmanTimes.ofPi`, and, for the random
halving, a model for every sample size `n` built from independent binomial draws. The parts are
checked at numerical values: ten meioses, a sample of ten, rates `u = 1` and `v = 2`, and a
sample of four.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.IBDSharedEndpoints

open Domains.Biology.PopulationGenetics.Coalescent.IBDSharedEndpoints

/-! ### Segment lengths -/

/-- The rate-one exponential law is a probability measure. -/
instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

/-- Ten meioses (`N = 100` haploids, an ancestor `t = 1/10` time units, ten generations, ago),
with the first crossovers given by the coordinates of a product of rate-one exponential laws:
the segment to the right is longer than `0.01` Morgans with probability `e^{-1/10}`, and the
segment around the focal position with probability `e^{-1/10} (1 + 1/10)`. -/
example :
    (Measure.pi fun _ : Fin 10 ⊕ Fin 10 => expMeasure 1).real
        {ω | (1 / 100 : ℝ) < ⨅ i, ω (Sum.inl i)} = Real.exp (-(1 / 10)) ∧
      (Measure.pi fun _ : Fin 10 ⊕ Fin 10 => expMeasure 1).real
        {ω | (1 / 100 : ℝ) < (⨅ i, ω (Sum.inr i)) + ⨅ i, ω (Sum.inl i)} =
          Real.exp (-(1 / 10)) * (1 + 1 / 10) := by
  have hind : iIndepFun (Sum.elim (fun i (ω : Fin 10 ⊕ Fin 10 → ℝ) => ω (Sum.inl i))
      (fun i ω => ω (Sum.inr i))) (Measure.pi fun _ : Fin 10 ⊕ Fin 10 => expMeasure 1) := by
    have h := iIndepFun_pi (μ := fun _ : Fin 10 ⊕ Fin 10 => expMeasure 1) (X := fun _ x => x)
      (fun _ => aemeasurable_id)
    convert h using 1
    funext j
    cases j <;> rfl
  have h := shared_recombination_endpoints.1 (Measure.pi fun _ : Fin 10 ⊕ Fin 10 => expMeasure 1)
    100 (1 / 10) 10 (fun i ω => ω (Sum.inl i)) (fun i ω => ω (Sum.inr i)) (by norm_num)
    (by norm_num) (fun _ => measurable_pi_apply _) (fun _ => measurable_pi_apply _)
    (fun i => (measurePreserving_eval (fun _ : Fin 10 ⊕ Fin 10 => expMeasure 1) (Sum.inl i)).hasLaw)
    (fun i => (measurePreserving_eval (fun _ : Fin 10 ⊕ Fin 10 => expMeasure 1) (Sum.inr i)).hasLaw)
    hind (1 / 100) (by norm_num)
  norm_num at h ⊢
  exact h

/-! ### Coalescent times -/

/-- A sample of ten haploids: the expected time to the most recent common ancestor is
`E[T⁺_{10:2}] = 2 (1 - 1/10) = 9/5`. -/
example : ∫ ω, ∑ l ∈ Icc 2 10, (KingmanTimes.ofPi 10).T l ω ∂piMeasure 10 = 9 / 5 := by
  obtain ⟨h1, h2⟩ := shared_recombination_endpoints.2.1 (piMeasure 10) 10 (KingmanTimes.ofPi 10)
    2 le_rfl (by norm_num)
  rw [h1, h2]
  norm_num

/-- A sample of ten haploids: the expected time until five lineages remain is
`E[T⁺_{10:6}] = 2 (1/5 - 1/10) = 1/5`. -/
example : ∫ ω, ∑ l ∈ Icc 6 10, (KingmanTimes.ofPi 10).T l ω ∂piMeasure 10 = 1 / 5 := by
  obtain ⟨h1, h2⟩ := shared_recombination_endpoints.2.1 (piMeasure 10) 10 (KingmanTimes.ofPi 10)
    6 (by norm_num) (by norm_num)
  rw [h1, h2]
  norm_num

/-! ### Merging of endpoints -/

/-- The exponential laws of rates `1, 1, 2` are probability measures. -/
instance (i : Fin 3) : IsProbabilityMeasure (expMeasure ((![1, 1, 2] : Fin 3 → ℝ) i)) :=
  isProbabilityMeasure_expMeasure (by fin_cases i <;> norm_num)

/-- Branch endpoints given by the coordinates of a product of exponential laws with rates
`u = 1`, `u = 1` and `v = 2`: the shared branch has the first crossover with probability
`v / (2 u + v) = 1/2`. -/
example : (Measure.pi fun i : Fin 3 => expMeasure ((![1, 1, 2] : Fin 3 → ℝ) i)).real
    {ω | min (min (ω 0) (ω 1)) (ω 2) = ω 2} = 1 / 2 := by
  have hind : iIndepFun ![fun ω : Fin 3 → ℝ => ω 0, fun ω => ω 1, fun ω => ω 2]
      (Measure.pi fun i : Fin 3 => expMeasure ((![1, 1, 2] : Fin 3 → ℝ) i)) := by
    have h := iIndepFun_pi (μ := fun i : Fin 3 => expMeasure ((![1, 1, 2] : Fin 3 → ℝ) i))
      (X := fun _ x => x) (fun _ => aemeasurable_id)
    convert h using 1
    funext i
    fin_cases i <;> rfl
  have h := shared_recombination_endpoints.2.2.1
    (Measure.pi fun i : Fin 3 => expMeasure ((![1, 1, 2] : Fin 3 → ℝ) i)) 1 2
    (fun ω => ω 0) (fun ω => ω 1) (fun ω => ω 2) one_pos two_pos (measurable_pi_apply _)
    (measurable_pi_apply _) (measurable_pi_apply _)
    (measurePreserving_eval (fun i : Fin 3 => expMeasure ((![1, 1, 2] : Fin 3 → ℝ) i)) 0).hasLaw
    (measurePreserving_eval (fun i : Fin 3 => expMeasure ((![1, 1, 2] : Fin 3 → ℝ) i)) 1).hasLaw
    (measurePreserving_eval (fun i : Fin 3 => expMeasure ((![1, 1, 2] : Fin 3 → ℝ) i)) 2).hasLaw
    hind
  rw [h]
  norm_num

/-- A sample of four, `j = 1` and `k = 2`: at twice the expected coalescent times the merging
probability is `(k - j) n / (n k + n j - 2 k j) = 1/2`. -/
example :
    let e₂ := ∫ ω, ∑ l ∈ Icc 2 4, (KingmanTimes.ofPi 4).T l ω ∂piMeasure 4
    let e₃ := ∫ ω, ∑ l ∈ Icc 3 4, (KingmanTimes.ofPi 4).T l ω ∂piMeasure 4
    2 * (e₂ - e₃) / (2 * (2 * e₃) + 2 * (e₂ - e₃)) = 1 / 2 := by
  intro e₂ e₃
  have h := (shared_recombination_endpoints.2.2.2.2.1 (piMeasure 4) 4 (KingmanTimes.ofPi 4) 1 2
    (2 * e₃) (2 * (e₂ - e₃)) le_rfl one_lt_two (by norm_num) (by ring) (by ring)).2.1
  rw [h]
  norm_num

/-- `j = 1` and `k = n`: the ratio is `1`. -/
example (n : ℕ) (hn : 2 ≤ n) :
    let e₂ := ∫ ω, ∑ l ∈ Icc 2 n, (KingmanTimes.ofPi n).T l ω ∂piMeasure n
    let e₁ := ∫ ω, ∑ l ∈ Icc (n + 1) n, (KingmanTimes.ofPi n).T l ω ∂piMeasure n
    2 * (e₂ - e₁) / (2 * (2 * e₁) + 2 * (e₂ - e₁)) = 1 := by
  intro e₂ e₁
  exact (shared_recombination_endpoints.2.2.2.2.1 (piMeasure n) n (KingmanTimes.ofPi n) 1 n
    (2 * e₁) (2 * (e₂ - e₁)) le_rfl (by omega) le_rfl (by ring) (by ring)).2.2.2 rfl rfl

/-- The rate-two exponential law is a probability measure. -/
instance : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure two_pos

/-- Zero-length branches below `c` carry no crossover, an endpoint at distance `∞`; with the
shared branch's endpoint exponential with rate `v = 2`, as an extended distance, the shared
branch has the first crossover with probability `1`. -/
example : (expMeasure 2).real
    {x : ℝ | min (min (∞ : ℝ≥0∞) ∞) (ENNReal.ofReal x) = ENNReal.ofReal x} = 1 :=
  shared_recombination_endpoints.2.2.2.1 (expMeasure 2) (fun _ => ∞) (fun _ => ∞)
    (fun x => ENNReal.ofReal x) (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)

/-- A sample of four, `j = 1` and `k = n = 4`: at twice the expected coalescent times the
branches below `c` have length `u = 0`, and then the shared branch has the first crossover with
probability `1`, equal to `v / (2 u + v)`. -/
example :
    let e₂ := ∫ ω, ∑ l ∈ Icc 2 4, (KingmanTimes.ofPi 4).T l ω ∂piMeasure 4
    let e₅ := ∫ ω, ∑ l ∈ Icc 5 4, (KingmanTimes.ofPi 4).T l ω ∂piMeasure 4
    2 * e₅ = 0 ∧ 2 * (e₂ - e₅) / (2 * (2 * e₅) + 2 * (e₂ - e₅)) = 1 ∧
      (expMeasure 2).real
        {x : ℝ | min (min (∞ : ℝ≥0∞) ∞) (ENNReal.ofReal x) = ENNReal.ofReal x} = 1 := by
  intro e₂ e₅
  have h := shared_recombination_endpoints.2.2.2.2.1 (piMeasure 4) 4 (KingmanTimes.ofPi 4) 1 4
    (2 * e₅) (2 * (e₂ - e₅)) le_rfl (by norm_num) le_rfl (by ring) (by ring)
  exact ⟨h.2.2.1 rfl, h.2.2.2 rfl rfl, shared_recombination_endpoints.2.2.2.1 (expMeasure 2)
    (fun _ => ∞) (fun _ => ∞) (fun x => ENNReal.ofReal x) (ae_of_all _ fun _ => rfl)
    (ae_of_all _ fun _ => rfl)⟩

/-- `j = 1`, `k = m + 2`, `n = 2 (m + 2)`: `j / k → 0`, so the merging probability tends to
`1`. -/
example : Tendsto (fun m : ℕ => (((m + 2 : ℕ) : ℝ) - (1 : ℕ)) * ((2 * (m + 2) : ℕ) : ℝ) /
    (((2 * (m + 2) : ℕ) : ℝ) * (m + 2 : ℕ) + ((2 * (m + 2) : ℕ) : ℝ) * (1 : ℕ) -
      2 * (m + 2 : ℕ) * (1 : ℕ))) atTop (𝓝 1) := by
  refine shared_recombination_endpoints.2.2.2.2.2.1 atTop (fun _ => 1) (fun m => m + 2)
    (fun m => 2 * (m + 2)) (fun m => ⟨le_rfl, by omega, by omega⟩) ?_
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun m => ?_
  simp only [Function.comp_apply, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat]
  ring

/-! ### Cost of deep coalescences -/

/-- `n = 0`: the sizes are all `0` on a one-point space. -/
example : ∫ _ : Unit, ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - (0 : ℕ)) ∂Measure.dirac () =
    (0 : ℕ) * ((0 : ℕ) - 1) / 2 ^ (2 * 1) := by
  refine shared_recombination_endpoints.2.2.2.2.2.2.1 (Measure.dirac ()) 0 (fun _ _ => 0)
    (fun _ => measurable_const) (ae_of_all _ fun _ => rfl) (fun i m k => ?_) 1 le_rfl
  by_cases hm : 0 = m <;> by_cases hk : 0 = k
  · subst hm hk
    simp
  · subst hm
    simp [hk, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero (Ne.symm hk))]
  · simp [hm]
  · simp [hm]

/-- The success probability `1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Independent binomial draws `ω i m ∼ Bin(m, 1/2)`, one for each step `i` and each possible
current size `m`. -/
noncomputable def halvingMeasure : Measure (ℕ → ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun m : ℕ => binomial m half

/-- The sizes of the random halving from `n`: `B 0 = n` and `B (i + 1) = ω i (B i)`, which under
`halvingMeasure` is a `Bin(B i, 1/2)` draw. -/
def halvingSizes (n : ℕ) : ℕ → (ℕ → ℕ → ℕ) → ℕ
  | 0, _ => n
  | i + 1, ω => ω i (halvingSizes n i ω)

/-- The draws of the steps strictly before `i`. -/
abbrev pastDraws (i : ℕ) : MeasurableSpace (ℕ → ℕ → ℕ) :=
  ⨆ l ∈ Set.Iio i, MeasurableSpace.comap (fun ω : ℕ → ℕ → ℕ => ω l) MeasurableSpace.pi

/-- Evaluating a sequence at a natural number is measurable. -/
lemma measurable_eval_pair : Measurable fun p : ℕ × (ℕ → ℕ) => p.2 p.1 :=
  measurable_from_prod_countable_right fun x => measurable_pi_apply x

/-- The size after `i` steps depends only on the draws of the first `i` steps. -/
lemma measurable_pastDraws_halvingSizes (n : ℕ) :
    ∀ i, Measurable[pastDraws i] (halvingSizes n i)
  | 0 => measurable_const
  | i + 1 => by
    have hle : pastDraws i ≤ pastDraws (i + 1) :=
      iSup₂_le fun l hl => le_iSup₂ (f := fun l (_ : l ∈ Set.Iio (i + 1)) =>
        MeasurableSpace.comap (fun ω : ℕ → ℕ → ℕ => ω l) MeasurableSpace.pi) l
          (Set.mem_Iio.2 (Nat.lt_succ_of_lt (Set.mem_Iio.1 hl)))
    have hi : Measurable[pastDraws (i + 1)] fun ω : ℕ → ℕ → ℕ => ω i :=
      Measurable.of_comap_le (le_iSup₂ (f := fun l (_ : l ∈ Set.Iio (i + 1)) =>
        MeasurableSpace.comap (fun ω : ℕ → ℕ → ℕ => ω l) MeasurableSpace.pi) i
          (Set.mem_Iio.2 (Nat.lt_succ_self i)))
    exact measurable_eval_pair.comp
      (((measurable_pastDraws_halvingSizes n i).mono hle le_rfl).prodMk hi)

/-- The sizes are measurable. -/
lemma measurable_halvingSizes (n i : ℕ) : Measurable (halvingSizes n i) :=
  (measurable_pastDraws_halvingSizes n i).mono
    (iSup₂_le fun l _ => (measurable_pi_apply l).comap_le) le_rfl

/-- The binomial step: given `B i = m`, the next size is `Bin(m, 1/2)`. -/
lemma halvingSizes_step (n i m k : ℕ) :
    halvingMeasure.real {ω | halvingSizes n i ω = m ∧ halvingSizes n (i + 1) ω = k} =
      halvingMeasure.real {ω | halvingSizes n i ω = m} * ((m.choose k : ℝ) / 2 ^ m) := by
  have hset : {ω | halvingSizes n i ω = m ∧ halvingSizes n (i + 1) ω = k} =
      {ω | halvingSizes n i ω = m} ∩ (fun ω : ℕ → ℕ → ℕ => ω i m) ⁻¹' {k} := by
    ext ω
    simp only [halvingSizes, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h1.symm ▸ h2⟩
  have hiIndep : iIndep (fun l => MeasurableSpace.comap (fun ω : ℕ → ℕ → ℕ => ω l)
      MeasurableSpace.pi) halvingMeasure :=
    (iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id)
  have hind := indep_iSup_of_disjoint (fun l => (measurable_pi_apply l).comap_le) hiIndep
    (S := Set.Iio i) (T := {i}) (Set.disjoint_singleton_right.2 (lt_irrefl i))
  have hs : MeasurableSet[pastDraws i] {ω | halvingSizes n i ω = m} :=
    measurable_pastDraws_halvingSizes n i (measurableSet_singleton m)
  have ht : MeasurableSet[⨆ l ∈ ({i} : Set ℕ), MeasurableSpace.comap
      (fun ω : ℕ → ℕ → ℕ => ω l) MeasurableSpace.pi] ((fun ω : ℕ → ℕ → ℕ => ω i m) ⁻¹' {k}) :=
    le_iSup₂ (f := fun l (_ : l ∈ ({i} : Set ℕ)) => MeasurableSpace.comap
      (fun ω : ℕ → ℕ → ℕ => ω l) MeasurableSpace.pi) i rfl _
      ⟨(fun r : ℕ → ℕ => r m) ⁻¹' {k}, measurable_pi_apply m (measurableSet_singleton k), rfl⟩
  have hmul := (Indep_iff _ _ halvingMeasure).1 hind _ _ hs ht
  have hlaw : halvingMeasure.map (fun ω : ℕ → ℕ → ℕ => ω i m) = binomial m half := by
    rw [show (fun ω : ℕ → ℕ → ℕ => ω i m) = (fun r : ℕ → ℕ => r m) ∘ fun ω => ω i from rfl,
      ← Measure.map_map (measurable_pi_apply m) (measurable_pi_apply i), halvingMeasure,
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hk : halvingMeasure.real ((fun ω : ℕ → ℕ → ℕ => ω i m) ⁻¹' {k}) =
      (m.choose k : ℝ) / 2 ^ m := by
    have hf : Measurable fun ω : ℕ → ℕ → ℕ => ω i m :=
      (measurable_pi_apply m).comp (measurable_pi_apply i)
    rw [← map_measureReal_apply hf (measurableSet_singleton k), hlaw, binomial_real_singleton]
    rcases le_or_gt k m with hkm | hkm
    · simp only [half]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at *
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkm, one_div_pow, mul_one_div]
    · simp [Nat.choose_eq_zero_of_lt hkm]
  rw [hset, measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hk]

/-- `halvingMeasure` is a probability measure. -/
instance : IsProbabilityMeasure halvingMeasure := by
  unfold halvingMeasure
  infer_instance

/-- A sample of four, one halving: `E[B₁ (B₀ - B₁)] = 4 · 3 / 4 = 3`. -/
example : ∫ ω, (halvingSizes 4 1 ω : ℝ) * ((halvingSizes 4 0 ω : ℝ) - halvingSizes 4 1 ω)
    ∂halvingMeasure = 3 := by
  rw [shared_recombination_endpoints.2.2.2.2.2.2.1 halvingMeasure 4 (halvingSizes 4)
    (measurable_halvingSizes 4) (ae_of_all _ fun _ => rfl) (halvingSizes_step 4) 1 le_rfl]
  norm_num

/-- The models `halvingSizes n`, one for each sample size, satisfy the hypotheses of the limit:
at the second halving, the mean number of comparisons plus one standard deviation, over
`n² / 16`, tends to `1`. -/
example : Tendsto (fun n : ℕ =>
    (∫ ω, (halvingSizes n 2 ω : ℝ) * ((halvingSizes n 1 ω : ℝ) - halvingSizes n 2 ω)
        ∂halvingMeasure +
      1 * √(Var[fun ω => (halvingSizes n 2 ω : ℝ) *
        ((halvingSizes n 1 ω : ℝ) - halvingSizes n 2 ω); halvingMeasure])) /
      ((n : ℝ) ^ 2 / 2 ^ (2 * 2))) atTop (𝓝 1) :=
  shared_recombination_endpoints.2.2.2.2.2.2.2 (fun _ => ℕ → ℕ → ℕ) (fun _ => halvingMeasure)
    halvingSizes (fun n => measurable_halvingSizes n) (fun _ => ae_of_all _ fun _ => rfl)
    (fun n => halvingSizes_step n) 2 (fun _ => 2)
    (Eventually.of_forall fun _ => ⟨one_le_two, le_rfl⟩) (fun _ => 1) (Asymptotics.isBigO_refl _ _)

/-- A depth that alternates between the first and the second halving with the sample size,
`j n = 1 + n % 2 ≤ 2`, and a coefficient alternating in sign: the limit is still `1`. -/
example : Tendsto (fun n : ℕ =>
    (∫ ω, (halvingSizes n (1 + n % 2) ω : ℝ) *
        ((halvingSizes n (1 + n % 2 - 1) ω : ℝ) - halvingSizes n (1 + n % 2) ω)
        ∂halvingMeasure +
      (-1) ^ n * √(Var[fun ω => (halvingSizes n (1 + n % 2) ω : ℝ) *
        ((halvingSizes n (1 + n % 2 - 1) ω : ℝ) - halvingSizes n (1 + n % 2) ω);
          halvingMeasure])) /
      ((n : ℝ) ^ 2 / 2 ^ (2 * (1 + n % 2)))) atTop (𝓝 1) := by
  refine shared_recombination_endpoints.2.2.2.2.2.2.2 (fun _ => ℕ → ℕ → ℕ)
    (fun _ => halvingMeasure) halvingSizes (fun n => measurable_halvingSizes n)
    (fun _ => ae_of_all _ fun _ => rfl) (fun n => halvingSizes_step n) 2 (fun n => 1 + n % 2)
    (Eventually.of_forall fun n => ⟨by omega, by omega⟩) (fun n => (-1) ^ n) ?_
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
  simp

end DomainsTest.Biology.PopulationGenetics.Coalescent.IBDSharedEndpoints
