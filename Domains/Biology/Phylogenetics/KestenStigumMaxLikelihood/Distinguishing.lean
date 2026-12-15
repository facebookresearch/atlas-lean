/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.SiteMGF

/-!
# Batteries are distinguishing

Roch–Sly, Proposition 1, for the batteries of `Battery.lean`: below the Kesten–Stigum
threshold, for suitable `ℓ`, every `Γ` and large `γ_t`, both error probabilities of the
distinguishing event of a battery of size `I` on `k` sites are at most `e^{-C k I}`.

The means of the statistic under `T⁰` and `T#` differ by at least `g₀ k I`, with
`g₀ = β² e^{-gΓ} (1 - e^{-Δ})` and `β` the reconstruction accuracy on locally dense trees
(Claim 3.1). The exponential moment of the statistic at one site is controlled by `siteMGF`, the
sites are independent, and a Chernoff bound concludes.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution MeasureTheory ProbabilityTheory

/-! ### Sites -/

section Sites

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem integral_pi_exp_sum (p : PMF α) (V : α → ℝ) (l : ℝ) (k : ℕ) :
    ∫ ω, Real.exp (l * ∑ j, V (ω j)) ∂(Measure.pi fun _ : Fin k => p.toMeasure) =
      pmfExp p (fun a => Real.exp (l * V a)) ^ k := by
  have h : (fun ω : Fin k → α => Real.exp (l * ∑ j, V (ω j))) =
      fun ω => ∏ j, Real.exp (l * V (ω j)) := by
    funext ω; rw [Finset.mul_sum, Real.exp_sum]
  rw [h, integral_fintype_prod_eq_prod (f := fun _ a => Real.exp (l * V a))]
  simp only [integral_toMeasure_eq_pmfExp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem integral_pi_sum (p : PMF α) (V : α → ℝ) (k : ℕ) :
    ∫ ω, ∑ j, V (ω j) ∂(Measure.pi fun _ : Fin k => p.toMeasure) = k * pmfExp p V := by
  rw [integral_finsetSum _ fun j _ => Integrable.of_finite]
  simp only [fun j => integral_comp_eval (μ := fun _ : Fin k => p.toMeasure) (i := j)
    (measurable_of_finite V).aestronglyMeasurable, integral_toMeasure_eq_pmfExp,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

-- Only the proof uses `Fintype α`.
set_option linter.unusedFintypeInType false in
/- **Chernoff bound** on a product of finite laws. -/
theorem pi_real_le_exp (p : PMF α) (k : ℕ) (Y : (Fin k → α) → ℝ) (t : ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin k => p.toMeasure).real {ω | t ≤ Y ω} ≤
      Real.exp (-s * t) * ∫ ω, Real.exp (s * Y ω) ∂(Measure.pi fun _ : Fin k => p.toMeasure) :=
  measure_ge_le_exp_mul_mgf t hs Integrable.of_finite

end Sites

/-! ### One tree -/

section Tree

variable {X : Type*} [DecidableEq X] [Fintype X]

theorem tvPair_le_one {β : Type*} [Fintype β] (μ ν : PMF β) : tvPair μ ν ≤ 1 := by
  unfold tvPair
  have h : ∑ a, |(μ a).toReal - (ν a).toReal| ≤ ∑ a, ((μ a).toReal + (ν a).toReal) :=
    Finset.sum_le_sum fun a _ => by
      have h1 : 0 ≤ (μ a).toReal := ENNReal.toReal_nonneg
      have h2 : 0 ≤ (ν a).toReal := ENNReal.toReal_nonneg
      rw [abs_le]; constructor <;> linarith
  rw [Finset.sum_add_distrib, sum_toReal_pmf, sum_toReal_pmf] at h
  linarith

omit [DecidableEq X] [Fintype X] in
theorem edist_ge {T : UTree X} {f : ℝ} (hT : ∀ w ∈ utreeEdgeLengths T, f ≤ w) {y z : List Bool}
    {tY tZ : RTree X} (hy : usub T y = some tY) (hz : usub T z = some tZ) :
    f * gdist y z ≤ edist T y z := by
  unfold edist gdist
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun e he =>
    hT _ (uw_mem (List.mem_toFinset.mp (pathE_subset_uaddrs hy hz he)))

variable {T : UTree X} {I : ℕ} (P : Fin I → TestPair T) (α : Fin I → ℝ) (γt : ℕ) {f : ℝ}

theorem abs_mean_far_le (hT : ∀ w ∈ utreeEdgeLengths T, f ≤ w) (hf0 : 0 ≤ f)
    (hnd : T.labels.Nodup) (hα : ∀ i, α i = 1 ∨ α i = -1)
    (hS : ∀ i, Disjoint (P i).SY (P i).SZ) {i : Fin I} (hi : i ∈ farSet P γt) :
    |pmfExp (leafLaw T) (Ustat P α i)| ≤ Real.exp (-f * γt) := by
  have hT0 : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w := fun w hw => hf0.trans (hT w hw)
  have hfar : ¬gdist (P i).y (P i).z < γt := (Finset.mem_filter.mp hi).2
  have h := (P i).pmfExp_U hT0 hnd (hS i) (α i)
  have hU : Ustat P α i = fun σ => α i * sHat (P i).RY σ * sHat (P i).RZ σ := rfl
  rw [hU, h, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have hα1 : |α i| = 1 := by rcases hα i with h' | h' <;> rw [h'] <;> norm_num
  have hY : |tvMargU (P i).RY| ≤ 1 := by
    unfold tvMargU; rw [abs_of_nonneg (tvPair_nonneg _ _)]; exact tvPair_le_one _ _
  have hZ : |tvMargU (P i).RZ| ≤ 1 := by
    unfold tvMargU; rw [abs_of_nonneg (tvPair_nonneg _ _)]; exact tvPair_le_one _ _
  have hd : f * γt ≤ edist T (P i).y (P i).z :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (not_lt.mp hfar)) hf0).trans
      (edist_ge hT (P i).hy (P i).hz)
  rw [hα1, one_mul]
  calc |tvMargU (P i).RY| * |tvMargU (P i).RZ| * Real.exp (-edist T (P i).y (P i).z)
      ≤ 1 * 1 * Real.exp (-edist T (P i).y (P i).z) := by gcongr
    _ ≤ Real.exp (-f * γt) := by rw [one_mul, one_mul]; exact Real.exp_le_exp.mpr (by linarith)

/- **The centred exponential moment of the statistic of one tree over `k` sites.** -/
theorem integral_exp_centred_le (hT : ∀ w ∈ utreeEdgeLengths T, f ≤ w) (hf0 : 0 ≤ f)
    (hnd : T.labels.Nodup) (hL : ∀ x : X, x ∈ T.labels) (hα : ∀ i, α i = 1 ∨ α i = -1)
    (hS : ∀ i, Disjoint (P i).SY (P i).SZ)
    (hF : ∀ i j, i ≠ j → Disjoint (Fpair P γt i) (Fpair P γt j)) (l : ℝ) (k : ℕ) :
    ∫ ω, Real.exp (-l * ((∑ j, ∑ i, Ustat P α i (ω j)) -
        k * ∑ i, pmfExp (leafLaw T) (Ustat P α i)))
      ∂(Measure.pi fun _ : Fin k => (leafLaw T).toMeasure) ≤
      Real.exp (k * (I * (|l| * Real.exp (-f * γt) + l ^ 2 / 2 +
        (Real.exp |l| - 1) * Real.exp (-f * ((γt + 1) / 2 : ℕ))))) := by
  set m := ∑ i, pmfExp (leafLaw T) (Ustat P α i)
  have hsplit : (fun ω : Fin k → (X → Bool) => Real.exp (-l * ((∑ j, ∑ i, Ustat P α i (ω j)) -
      k * m))) = fun ω => Real.exp (l * k * m) *
        Real.exp (-l * ∑ j, ∑ i, Ustat P α i (ω j)) := by
    funext ω; rw [← Real.exp_add]; ring_nf
  rw [hsplit, integral_const_mul, integral_pi_exp_sum (leafLaw T) (fun σ => ∑ i, Ustat P α i σ)]
  have hsite := siteMGF P α γt hT hf0 hnd hL hα hS hF l
  have hfar : -l * ∑ i ∈ nearSet P γt, pmfExp (leafLaw T) (Ustat P α i) + l * m ≤
      I * (|l| * Real.exp (-f * γt)) := by
    have hm : m = ∑ i ∈ nearSet P γt, pmfExp (leafLaw T) (Ustat P α i) +
        ∑ i ∈ farSet P γt, pmfExp (leafLaw T) (Ustat P α i) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hm]
    have hb : l * ∑ i ∈ farSet P γt, pmfExp (leafLaw T) (Ustat P α i) ≤
        (farSet P γt).card * (|l| * Real.exp (-f * γt)) := by
      calc l * ∑ i ∈ farSet P γt, pmfExp (leafLaw T) (Ustat P α i)
          ≤ |l * ∑ i ∈ farSet P γt, pmfExp (leafLaw T) (Ustat P α i)| := le_abs_self _
        _ ≤ |l| * ∑ i ∈ farSet P γt, |pmfExp (leafLaw T) (Ustat P α i)| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (abs_nonneg l)
        _ ≤ |l| * ∑ i ∈ farSet P γt, Real.exp (-f * γt) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
              abs_mean_far_le P α γt hT hf0 hnd hα hS hi) (abs_nonneg l)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcard : ((farSet P γt).card : ℝ) ≤ I := by
      exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    have : 0 ≤ |l| * Real.exp (-f * γt) := mul_nonneg (abs_nonneg l) (Real.exp_pos _).le
    nlinarith
  have hc : 0 ≤ (Real.exp |l| - 1) * Real.exp (-f * ((γt + 1) / 2 : ℕ)) :=
    mul_nonneg (by have := Real.one_le_exp (abs_nonneg l); linarith) (Real.exp_pos _).le
  have hcard : ((farSet P γt).card : ℝ) ≤ I := by
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  have hsite' : pmfExp (leafLaw T) (fun σ => Real.exp (-l * ∑ i, Ustat P α i σ)) ≤
      Real.exp (-l * ∑ i ∈ nearSet P γt, pmfExp (leafLaw T) (Ustat P α i) + l ^ 2 * I / 2 +
        I * ((Real.exp |l| - 1) * Real.exp (-f * ((γt + 1) / 2 : ℕ)))) :=
    hsite.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hnn : 0 ≤ pmfExp (leafLaw T) (fun σ => Real.exp (-l * ∑ i, Ustat P α i σ)) :=
    pmfExp_nonneg' _ fun _ => (Real.exp_pos _).le
  calc Real.exp (l * k * m) * pmfExp (leafLaw T) (fun σ => Real.exp (-l * ∑ i, Ustat P α i σ)) ^ k
      ≤ Real.exp (l * k * m) * Real.exp (-l * ∑ i ∈ nearSet P γt,
          pmfExp (leafLaw T) (Ustat P α i) + l ^ 2 * I / 2 +
          I * ((Real.exp |l| - 1) * Real.exp (-f * ((γt + 1) / 2 : ℕ)))) ^ k := by
        gcongr
    _ = Real.exp (k * ((-l * ∑ i ∈ nearSet P γt, pmfExp (leafLaw T) (Ustat P α i) + l * m) +
          l ^ 2 * I / 2 + I * ((Real.exp |l| - 1) * Real.exp (-f * ((γt + 1) / 2 : ℕ))))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
        nlinarith

end Tree

/-! ### The test pairs of a battery -/

section BatteryPairs

variable {X : Type*} [DecidableEq X]

/- The test pair given by the cluster and co-hanging requirements. -/
noncomputable def PairOK.toTestPair {T : UTree X} {ℓ ℘ : ℕ} {y z : List Bool} {SY SZ : Finset X}
    (h : PairOK T ℓ ℘ y z SY SZ) : TestPair T where
  y := y
  z := z
  SY := SY
  SZ := SZ
  tY := Classical.choose (testTree_some (Classical.choose_spec h.1).1)
  tZ := Classical.choose (testTree_some (Classical.choose_spec h.2.1).1)
  RY := Classical.choose h.1
  RZ := Classical.choose h.2.1
  hy := (Classical.choose_spec (testTree_some (Classical.choose_spec h.1).1)).1
  hz := (Classical.choose_spec (testTree_some (Classical.choose_spec h.2.1).1)).1
  hRY := (Classical.choose_spec (testTree_some (Classical.choose_spec h.1).1)).2
  hRZ := (Classical.choose_spec (testTree_some (Classical.choose_spec h.2.1).1)).2
  hSY := (Classical.choose_spec h.1).2.1
  hSZ := (Classical.choose_spec h.2.1).2.1
  hYZ := h.2.2.1
  hco := h.2.2.2

/- The test pair given by the co-hanging requirements. -/
noncomputable def PairCoh.toTestPair {T : UTree X} {y z : List Bool} {SY SZ : Finset X}
    (h : PairCoh T y z SY SZ) : TestPair T where
  y := y
  z := z
  SY := SY
  SZ := SZ
  tY := Classical.choose (testTree_some (Classical.choose_spec h.1).1)
  tZ := Classical.choose (testTree_some (Classical.choose_spec h.2.1).1)
  RY := Classical.choose h.1
  RZ := Classical.choose h.2.1
  hy := (Classical.choose_spec (testTree_some (Classical.choose_spec h.1).1)).1
  hz := (Classical.choose_spec (testTree_some (Classical.choose_spec h.2.1).1)).1
  hRY := (Classical.choose_spec (testTree_some (Classical.choose_spec h.1).1)).2
  hRZ := (Classical.choose_spec (testTree_some (Classical.choose_spec h.2.1).1)).2
  hSY := (Classical.choose_spec h.1).2
  hSZ := (Classical.choose_spec h.2.1).2
  hYZ := h.2.2.1
  hco := h.2.2.2

theorem PairOK.testTree_eq {T : UTree X} {ℓ ℘ : ℕ} {y z : List Bool} {SY SZ : Finset X}
    (h : PairOK T ℓ ℘ y z SY SZ) :
    testTree T y SY = some h.toTestPair.RY ∧ testTree T z SZ = some h.toTestPair.RZ :=
  ⟨(Classical.choose_spec h.1).1, (Classical.choose_spec h.2.1).1⟩

theorem PairOK.locDense {T : UTree X} {ℓ ℘ : ℕ} {y z : List Bool} {SY SZ : Finset X}
    (h : PairOK T ℓ ℘ y z SY SZ) :
    LocDense ℓ ℘ h.toTestPair.RY ∧ LocDense ℓ ℘ h.toTestPair.RZ :=
  ⟨(Classical.choose_spec h.1).2.2, (Classical.choose_spec h.2.1).2.2⟩

omit [DecidableEq X] in
theorem edist_self (T : UTree X) (y : List Bool) : edist T y y = 0 := by
  simp [edist, pathE]

variable {T₀ T₁ : UTree X} {ℓ ℘ Γ γt : ℕ} {Δ : ℝ} {I : ℕ} (B : Battery T₀ T₁ ℓ ℘ Γ γt Δ I)

-- The test pairs of a battery in `T⁰` and in `T#`.
noncomputable def Battery.pair0 (i : Fin I) : TestPair T₀ := (B.pair₀ i).toTestPair

noncomputable def Battery.pair1 (i : Fin I) : TestPair T₁ := (B.pair₁ i).toTestPair

theorem Battery.alpha_pm (i : Fin I) : B.alpha i = 1 ∨ B.alpha i = -1 := by
  unfold Battery.alpha; split_ifs <;> simp

/- In a battery, the two leaf sets of each panel are disjoint. -/
theorem Battery.disjoint_SY_SZ (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup) (hΔ : 0 < Δ)
    (i : Fin I) : Disjoint (B.panel i).SY (B.panel i).SZ := by
  rw [Finset.disjoint_left]
  intro x hY hZ
  have h0 := (B.pair0 i).eq_of_mem_inter hnd₀ (x := x) hY hZ
  have h1 := (B.pair1 i).eq_of_mem_inter hnd₁ (x := x) hY hZ
  have hg := B.gap i
  change (B.pair0 i).y = (B.pair0 i).z ∧ _ at h0
  change (B.pair1 i).y = (B.pair1 i).z ∧ _ at h1
  simp only [Battery.pair0, Battery.pair1, PairOK.toTestPair, PairCoh.toTestPair] at h0 h1
  rw [h0.1, h1.1, edist_self, edist_self, sub_zero, abs_zero] at hg
  linarith

end BatteryPairs

section BatteryStat

variable {X : Type*} [DecidableEq X] [Fintype X]
variable {T₀ T₁ : UTree X} {ℓ ℘ Γ γt : ℕ} {Δ : ℝ} {I : ℕ} (B : Battery T₀ T₁ ℓ ℘ Γ γt Δ I)

omit [Fintype X] in
theorem Battery.stat_eq (k : ℕ) (data : Fin k → X → Bool) :
    B.stat k data = ∑ j, ∑ i, Ustat B.pair0 B.alpha i (data j) := by
  unfold Battery.stat
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hY, hZ⟩ := (B.pair₀ i).testTree_eq
  simp only [Ustat, Battery.pair0, hY, hZ, sHatO]

omit [Fintype X] in
theorem Battery.Fpair0 (i : Fin I) :
    Fpair B.pair0 γt i =
      pairF T₀ γt (B.panel i).y₀ (B.panel i).z₀ (B.panel i).SY (B.panel i).SZ := rfl

omit [Fintype X] in
theorem Battery.Fpair1 (i : Fin I) :
    Fpair B.pair1 γt i =
      pairF T₁ γt (B.panel i).y₁ (B.panel i).z₁ (B.panel i).SY (B.panel i).SZ := rfl

-- Only the proof uses `Fintype X`.
set_option linter.unusedFintypeInType false in
/- Matching test subtrees give the same statistic in `T⁰` and `T#`. -/
theorem Battery.Ustat_pair1 (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup)
    (hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w) (hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w) :
    Ustat B.pair0 B.alpha = Ustat B.pair1 B.alpha := by
  funext i σ
  unfold Ustat
  rw [sHat_eq_of_matching hnd₀ hnd₁ hT₀ hT₁ (B.pair0 i).hy (B.pair1 i).hy (B.pair0 i).hRY
      (B.pair1 i).hRY (B.pair0 i).hSY (B.pair1 i).hSY (B.matchY i),
    sHat_eq_of_matching hnd₀ hnd₁ hT₀ hT₁ (B.pair0 i).hz (B.pair1 i).hz (B.pair0 i).hRZ
      (B.pair1 i).hRZ (B.pair0 i).hSZ (B.pair1 i).hSZ (B.matchZ i)]

theorem Battery.tv_pair1 (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup)
    (hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w) (hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w)
    (i : Fin I) : tvMargU (B.pair1 i).RY = tvMargU (B.pair0 i).RY ∧
      tvMargU (B.pair1 i).RZ = tvMargU (B.pair0 i).RZ := by
  unfold tvMargU
  constructor
  · rw [margU_eq_of_matching hnd₀ hnd₁ hT₀ hT₁ (B.pair0 i).hy (B.pair1 i).hy (B.pair0 i).hRY
      (B.pair1 i).hRY (B.pair0 i).hSY (B.pair1 i).hSY (B.matchY i),
      margU_eq_of_matching hnd₀ hnd₁ hT₀ hT₁ (B.pair0 i).hy (B.pair1 i).hy (B.pair0 i).hRY
      (B.pair1 i).hRY (B.pair0 i).hSY (B.pair1 i).hSY (B.matchY i)]
  · rw [margU_eq_of_matching hnd₀ hnd₁ hT₀ hT₁ (B.pair0 i).hz (B.pair1 i).hz (B.pair0 i).hRZ
      (B.pair1 i).hRZ (B.pair0 i).hSZ (B.pair1 i).hSZ (B.matchZ i),
      margU_eq_of_matching hnd₀ hnd₁ hT₀ hT₁ (B.pair0 i).hz (B.pair1 i).hz (B.pair0 i).hRZ
      (B.pair1 i).hRZ (B.pair0 i).hSZ (B.pair1 i).hSZ (B.matchZ i)]

end BatteryStat

section Gap

variable {X : Type*} [DecidableEq X] [Fintype X]

omit [DecidableEq X] [Fintype X] in
theorem edist_le {T : UTree X} {g : ℝ} (hT : ∀ w ∈ utreeEdgeLengths T, w ≤ g) {y z : List Bool}
    {tY tZ : RTree X} (hy : usub T y = some tY) (hz : usub T z = some tZ) :
    edist T y z ≤ g * gdist y z := by
  unfold edist gdist
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun e he =>
    hT _ (uw_mem (List.mem_toFinset.mp (pathE_subset_uaddrs hy hz he)))

theorem exp_sub_exp_ge {a b Δ M : ℝ} (hab : a + Δ ≤ b) (ha : a ≤ M) (hΔ : 0 ≤ Δ) :
    Real.exp (-M) * (1 - Real.exp (-Δ)) ≤ Real.exp (-a) - Real.exp (-b) := by
  have h1 : Real.exp (-b) ≤ Real.exp (-a) * Real.exp (-Δ) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-M) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have h3 : 0 ≤ 1 - Real.exp (-Δ) := by
    have := Real.exp_le_one_iff.mpr (by linarith : -Δ ≤ 0); linarith
  nlinarith [mul_le_mul_of_nonneg_right h2 h3]

variable {T₀ T₁ : UTree X} {ℓ ℘ Γ γt : ℕ} {Δ : ℝ} {I : ℕ} (B : Battery T₀ T₁ ℓ ℘ Γ γt Δ I)

/- **The gap between the means of a panel's term** under `T⁰` and `T#`. -/
theorem Battery.mean_gap {g : ℝ} (hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w ∧ w ≤ g)
    (hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w ∧ w ≤ g) (hnd₀ : T₀.labels.Nodup)
    (hnd₁ : T₁.labels.Nodup) (hg0 : 0 ≤ g) (hΔ : 0 < Δ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ i, β ≤ tvMargU (B.pair0 i).RY ∧ β ≤ tvMargU (B.pair0 i).RZ) (i : Fin I) :
    β ^ 2 * (Real.exp (-(g * Γ)) * (1 - Real.exp (-Δ))) ≤
      pmfExp (leafLaw T₀) (Ustat B.pair0 B.alpha i) -
        pmfExp (leafLaw T₁) (Ustat B.pair1 B.alpha i) := by
  have hT₀' : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => (hT₀ w hw).1
  have hT₁' : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => (hT₁ w hw).1
  have hS := B.disjoint_SY_SZ hnd₀ hnd₁ hΔ i
  have e0 := (B.pair0 i).pmfExp_U hT₀' hnd₀ hS (B.alpha i)
  have e1 := (B.pair1 i).pmfExp_U hT₁' hnd₁ hS (B.alpha i)
  obtain ⟨tY, tZ⟩ := B.tv_pair1 hnd₀ hnd₁ hT₀' hT₁' i
  have hU0 : Ustat B.pair0 B.alpha i =
      fun σ => B.alpha i * sHat (B.pair0 i).RY σ * sHat (B.pair0 i).RZ σ := rfl
  have hU1 : Ustat B.pair1 B.alpha i =
      fun σ => B.alpha i * sHat (B.pair1 i).RY σ * sHat (B.pair1 i).RZ σ := rfl
  rw [hU0, hU1, e0, e1, tY, tZ]
  set d₀ := edist T₀ (B.pair0 i).y (B.pair0 i).z
  set d₁ := edist T₁ (B.pair1 i).y (B.pair1 i).z
  set τ := tvMargU (B.pair0 i).RY * tvMargU (B.pair0 i).RZ
  have hτ : β ^ 2 ≤ τ := by
    rw [sq]; exact mul_le_mul (hβ i).1 (hβ i).2 hβ0 (hβ0.trans (hβ i).1)
  have hgap := B.gap i
  change Δ ≤ |d₀ - d₁| at hgap
  -- the closer root pair is within `gΓ`
  have hprox : min d₀ d₁ ≤ g * Γ := by
    rcases B.proximal i with h | h
    · refine (min_le_left _ _).trans ((edist_le (fun w hw => (hT₀ w hw).2) (B.pair0 i).hy
        (B.pair0 i).hz).trans ?_)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.le) hg0
    · refine (min_le_right _ _).trans ((edist_le (fun w hw => (hT₁ w hw).2) (B.pair1 i).hy
        (B.pair1 i).hz).trans ?_)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.le) hg0
  have hcore : 0 ≤ Real.exp (-(g * Γ)) * (1 - Real.exp (-Δ)) := by
    have := Real.exp_le_one_iff.mpr (by linarith : -Δ ≤ 0)
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  unfold Battery.alpha
  split_ifs with hlt
  · -- `d₀ < d₁`
    change d₀ < d₁ at hlt
    have hab : d₀ + Δ ≤ d₁ := by
      rw [abs_sub_comm, abs_of_pos (by linarith)] at hgap; linarith
    have h := exp_sub_exp_ge (M := g * Γ) hab (by rwa [min_eq_left hlt.le] at hprox) hΔ.le
    calc β ^ 2 * (Real.exp (-(g * Γ)) * (1 - Real.exp (-Δ)))
        ≤ τ * (Real.exp (-d₀) - Real.exp (-d₁)) := mul_le_mul hτ h hcore
          (hβ0.trans (hβ i).1 |> fun h' => mul_nonneg h' (hβ0.trans (hβ i).2))
      _ = _ := by ring
  · -- `d₁ ≤ d₀`
    push Not at hlt
    change d₁ ≤ d₀ at hlt
    have hab : d₁ + Δ ≤ d₀ := by
      rw [abs_of_nonneg (by linarith)] at hgap; linarith
    have h := exp_sub_exp_ge (M := g * Γ) hab (by rwa [min_eq_right hlt] at hprox) hΔ.le
    calc β ^ 2 * (Real.exp (-(g * Γ)) * (1 - Real.exp (-Δ)))
        ≤ τ * (Real.exp (-d₁) - Real.exp (-d₀)) := mul_le_mul hτ h hcore
          (hβ0.trans (hβ i).1 |> fun h' => mul_nonneg h' (hβ0.trans (hβ i).2))
      _ = _ := by ring

end Gap

/-! ### Constants -/

/- The flow parameters of Claim 3.1 hold for all large `ℓ`. -/
theorem exists_dense_params_all {g : ℝ} (hg0 : 0 ≤ g) (hg : Real.exp (2 * g) < 2) (℘ : ℕ) :
    ∃ s : ℝ, 1 ≤ s ∧ Real.exp (2 * g) < s ∧ ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, 1 ≤ ℓ ∧ ℘ < 2 ^ ℓ ∧
      s ^ ℓ ≤ ((2 ^ ℓ - ℘ : ℕ) : ℝ) := by
  set s := (Real.exp (2 * g) + 2) / 2
  have he1 : 1 ≤ Real.exp (2 * g) := Real.one_le_exp (by linarith)
  refine ⟨s, by simp only [s]; linarith, by simp only [s]; linarith, ?_⟩
  have hs2 : s / 2 < 1 := by simp only [s]; linarith
  have hs0 : 0 ≤ s / 2 := by simp only [s]; positivity
  obtain ⟨L₁, hL₁⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hs2
  obtain ⟨L₂, hL₂⟩ := pow_unbounded_of_one_lt (2 * (℘ : ℝ)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨L₁ + L₂ + 1, fun ℓ hℓ => ?_⟩
  have h1 : (2 * (℘ : ℝ)) < 2 ^ ℓ :=
    hL₂.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have h2 : (s / 2) ^ ℓ < 1 / 2 :=
    (pow_le_pow_of_le_one hs0 hs2.le (by omega : L₁ ≤ ℓ)).trans_lt hL₁
  have h℘ : ℘ < 2 ^ ℓ := by
    have : (℘ : ℝ) < 2 ^ ℓ := by have := Nat.cast_nonneg (α := ℝ) ℘; linarith
    exact_mod_cast this
  refine ⟨by omega, h℘, ?_⟩
  rw [Nat.cast_sub h℘.le]
  push_cast
  have h2l : (0 : ℝ) < 2 ^ ℓ := by positivity
  calc s ^ ℓ = (s / 2 * 2) ^ ℓ := by rw [div_mul_cancel₀ s two_ne_zero]
    _ = (s / 2) ^ ℓ * 2 ^ ℓ := mul_pow _ _ _
    _ ≤ 1 / 2 * 2 ^ ℓ := mul_le_mul_of_nonneg_right h2.le h2l.le
    _ ≤ 2 ^ ℓ - ℘ := by linarith

theorem exp_sub_one_le_two_mul {l : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ 1 / 2) :
    Real.exp l - 1 ≤ 2 * l := by
  have h1 : 1 - l ≤ Real.exp (-l) := by have := Real.add_one_le_exp (-l); linarith
  have h2 : Real.exp l * Real.exp (-l) = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp l := Real.exp_pos l
  nlinarith

theorem exists_exp_neg_le {f ε : ℝ} (hf : 0 < f) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ γ : ℕ, N ≤ γ → Real.exp (-f * (γ / 2 : ℝ)) ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (f * ε))
  refine ⟨N, fun γ hγ => ?_⟩
  have hγ' : 2 / (f * ε) < γ := hN.trans_le (by exact_mod_cast hγ)
  have hx : 1 / ε < f * (γ / 2 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)] at hγ'
    rw [div_lt_iff₀ hε]; nlinarith
  have h1 : 1 + f * (γ / 2 : ℝ) ≤ Real.exp (f * (γ / 2 : ℝ)) := by
    have := Real.add_one_le_exp (f * (γ / 2 : ℝ)); linarith
  have hx' : ε⁻¹ ≤ Real.exp (f * (γ / 2 : ℝ)) := by rw [← one_div]; linarith
  rw [neg_mul, Real.exp_neg]
  exact inv_le_of_inv_le₀ hε hx'

theorem exp_two_mul_lt_two {g : ℝ} (hg : g < kestenStigumThreshold) : Real.exp (2 * g) < 2 := by
  have h : Real.exp (2 * kestenStigumThreshold) = 2 := by
    unfold kestenStigumThreshold
    rw [show 2 * Real.log (Real.sqrt 2) = Real.log (Real.sqrt 2) + Real.log (Real.sqrt 2) by ring,
      Real.exp_add, Real.exp_log (by positivity), Real.mul_self_sqrt (by norm_num)]
  calc Real.exp (2 * g) < Real.exp (2 * kestenStigumThreshold) := Real.exp_lt_exp.mpr (by linarith)
    _ = 2 := h

/-! ### The proposition -/

section Main

variable {n : ℕ} {T₀ T₁ : UTree (Fin n)} {ℓ ℘ Γ γt : ℕ} {Δ : ℝ} {I : ℕ}

theorem Battery.integral_stat (B : Battery T₀ T₁ ℓ ℘ Γ γt Δ I) (k : ℕ) (T : UTree (Fin n))
    (P : Fin I → TestPair T) (hP : Ustat B.pair0 B.alpha = Ustat P B.alpha) :
    ∫ d, B.stat k d ∂(Measure.pi fun _ : Fin k => (leafLaw T).toMeasure) =
      k * ∑ i, pmfExp (leafLaw T) (Ustat P B.alpha i) := by
  simp only [B.stat_eq, hP]
  rw [integral_pi_sum (leafLaw T) (fun σ => ∑ i, Ustat P B.alpha i σ),
    pmfExp_finset_sum (leafLaw T) Finset.univ (fun i σ => Ustat P B.alpha i σ)]

/-- **Batteries are distinguishing.** For `0 < Δ < f ≤ g` with `g` below the Kesten–Stigum
threshold, `BatteriesDistinguish f g Δ` holds: Roch–Sly, Proposition 1, for the batteries of this
formalization. The proof follows the source's random-cluster argument; the bound on the peeled
terms, which replaces its conditional independence, is derived here.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (Proposition 1)][roch2017phase]. -/
theorem batteriesDistinguish {f g Δ : ℝ} (hΔ : 0 < Δ) (hΔf : Δ < f) (hfg : f ≤ g)
    (hg : g < kestenStigumThreshold) : BatteriesDistinguish f g Δ := by
  intro ℘
  have hf0 : 0 < f := hΔ.trans hΔf
  have hg0 : 0 ≤ g := hf0.le.trans hfg
  obtain ⟨s, hs1, hgs, ℓ₀, hℓ₀⟩ := exists_dense_params_all hg0 (exp_two_mul_lt_two hg) ℘
  refine ⟨ℓ₀, fun ℓ hℓ Γ => ?_⟩
  obtain ⟨hℓ1, h℘, hsρ⟩ := hℓ₀ ℓ hℓ
  set q' := Real.exp (2 * g) / s
  set K := 1 + ((2 ^ ℓ - ℘ : ℕ) : ℝ) * q' / (1 - q')
  have hq'0 : 0 ≤ q' := div_nonneg (Real.exp_pos _).le (by linarith)
  have hq'1 : q' < 1 := (div_lt_one (by linarith)).mpr hgs
  have hK1 : 1 ≤ K := by
    have : 0 ≤ ((2 ^ ℓ - ℘ : ℕ) : ℝ) * q' / (1 - q') :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hq'0) (by linarith)
    simp only [K]; linarith
  set β := 1 / K
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < K)).mpr hK1
  set g₀ := β ^ 2 * (Real.exp (-(g * Γ)) * (1 - Real.exp (-Δ)))
  have hD1 : Real.exp (-Δ) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hg₀ : 0 < g₀ := by
    have : 0 < 1 - Real.exp (-Δ) := by linarith
    positivity
  have hg₀1 : g₀ ≤ 1 := by
    have h1 : β ^ 2 ≤ 1 := pow_le_one₀ hβ0.le hβ1
    have h2 : Real.exp (-(g * Γ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have : 0 ≤ g * Γ := (by positivity); linarith)
    have h3 : 1 - Real.exp (-Δ) ≤ 1 := by linarith [Real.exp_pos (-Δ)]
    have h4 : 0 ≤ 1 - Real.exp (-Δ) := by linarith
    calc g₀ ≤ 1 * (1 * 1) := by
          simp only [g₀]; gcongr
      _ = 1 := by ring
  obtain ⟨N, hN⟩ := exists_exp_neg_le hf0 (by positivity : 0 < g₀ / 32)
  refine ⟨N, fun γt hγt => ⟨g₀ ^ 2 / 16, by positivity, ?_⟩⟩
  intro n T₀ hT₀ T₁ hT₁ I B k
  obtain ⟨⟨hnd₀, hL₀⟩, hlen₀⟩ := hT₀
  obtain ⟨⟨hnd₁, hL₁⟩, hlen₁⟩ := hT₁
  have hfT₀ : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w := fun w hw => (hlen₀ w hw).1
  have hfT₁ : ∀ w ∈ utreeEdgeLengths T₁, f ≤ w := fun w hw => (hlen₁ w hw).1
  have h0T₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => hf0.le.trans (hfT₀ w hw)
  have h0T₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => hf0.le.trans (hfT₁ w hw)
  have hgT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w ∧ w ≤ g := fun w hw => ⟨h0T₀ w hw, (hlen₀ w hw).2.1⟩
  have hgT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w ∧ w ≤ g := fun w hw => ⟨h0T₁ w hw, (hlen₁ w hw).2.1⟩
  -- the small terms
  set l := g₀ / 4
  have hl0 : 0 ≤ l := by positivity
  have hlabs : |l| = l := abs_of_nonneg hl0
  have hhalf : Real.exp (-f * (γt / 2 : ℝ)) ≤ g₀ / 32 := hN γt hγt
  have he1 : Real.exp (-f * γt) ≤ g₀ / 16 := by
    have : Real.exp (-f * γt) ≤ Real.exp (-f * (γt / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by have : (0 : ℝ) ≤ γt := Nat.cast_nonneg _; nlinarith)
    linarith
  have he2 : Real.exp (-f * ((γt + 1) / 2 : ℕ)) ≤ g₀ / 32 := by
    have hc : (γt / 2 : ℝ) ≤ ((γt + 1) / 2 : ℕ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have : γt ≤ (γt + 1) / 2 * 2 := by omega
      exact_mod_cast this
    have : Real.exp (-f * ((γt + 1) / 2 : ℕ)) ≤ Real.exp (-f * (γt / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hc : Real.exp |l| - 1 ≤ 2 * l := by
    rw [hlabs]; exact exp_sub_one_le_two_mul hl0 (by simp only [l]; linarith)
  have hc0 : 0 ≤ Real.exp |l| - 1 := by have := Real.one_le_exp (abs_nonneg l); linarith
  have hexp : -l * (k * I * g₀ / 2) + k * (I * (|l| * Real.exp (-f * γt) + l ^ 2 / 2 +
      (Real.exp |l| - 1) * Real.exp (-f * ((γt + 1) / 2 : ℕ)))) ≤ -(g₀ ^ 2 / 16) * k * I := by
    have hkI : (0 : ℝ) ≤ k * I := by positivity
    have hin : |l| * Real.exp (-f * γt) + l ^ 2 / 2 +
        (Real.exp |l| - 1) * Real.exp (-f * ((γt + 1) / 2 : ℕ)) ≤
        l * (g₀ / 16) + l ^ 2 / 2 + 2 * l * (g₀ / 32) := by
      have h1 := mul_le_mul_of_nonneg_left he1 (abs_nonneg l)
      have h2 := mul_le_mul hc he2 (Real.exp_pos _).le (by positivity)
      have h3 : |l| * (g₀ / 16) = l * (g₀ / 16) := by rw [hlabs]
      linarith
    have : k * (I * (|l| * Real.exp (-f * γt) + l ^ 2 / 2 +
        (Real.exp |l| - 1) * Real.exp (-f * ((γt + 1) / 2 : ℕ)))) ≤
        k * I * (l * (g₀ / 16) + l ^ 2 / 2 + 2 * l * (g₀ / 32)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hin hkI
    have heq : -l * (k * I * g₀ / 2) + k * I * (l * (g₀ / 16) + l ^ 2 / 2 + 2 * l * (g₀ / 32)) =
        -(g₀ ^ 2 / 16) * k * I := by simp only [l]; ring
    linarith
  -- reconstruction accuracy on the test subtrees
  have hβ : ∀ i, β ≤ tvMargU (B.pair0 i).RY ∧ β ≤ tvMargU (B.pair0 i).RZ := by
    intro i
    have hK0 : 0 < K := by linarith
    have key : ∀ (R : RTreeU (Fin n)), (∀ w ∈ R.lengths, 0 ≤ w ∧ w ≤ g) → R.labels.Nodup →
        LocDense ℓ ℘ R → β ≤ tvMargU R := by
      intro R hR hRnd hRD
      have := one_le_tvMargU_mul hℓ1 h℘ hs1 hgs hsρ R hR hRnd hRD
      simp only [β]; rw [div_le_iff₀ hK0]; linarith
    obtain ⟨hDY, hDZ⟩ := (B.pair₀ i).locDense
    refine ⟨key _ (fun w hw => hgT₀ w (usub_lengths_subset (B.pair0 i).hy w
      (prune_lengths_subset (B.pair0 i).hRY w hw)))
      (prune_labels_nodup (B.pair0 i).hRY (usub_labels_nodup hnd₀ (B.pair0 i).hy)) hDY,
      key _ (fun w hw => hgT₀ w (usub_lengths_subset (B.pair0 i).hz w
      (prune_lengths_subset (B.pair0 i).hRZ w hw)))
      (prune_labels_nodup (B.pair0 i).hRZ (usub_labels_nodup hnd₀ (B.pair0 i).hz)) hDZ⟩
  -- disjointness
  have hS : ∀ i, Disjoint (B.pair0 i).SY (B.pair0 i).SZ := B.disjoint_SY_SZ hnd₀ hnd₁ hΔ
  have hS1 : ∀ i, Disjoint (B.pair1 i).SY (B.pair1 i).SZ := B.disjoint_SY_SZ hnd₀ hnd₁ hΔ
  have hF0 : ∀ i j, i ≠ j → Disjoint (Fpair B.pair0 γt i) (Fpair B.pair0 γt j) :=
    fun i j h => by rw [B.Fpair0, B.Fpair0]; exact B.disjoint₀ i j h
  have hF1 : ∀ i j, i ≠ j → Disjoint (Fpair B.pair1 γt i) (Fpair B.pair1 γt j) :=
    fun i j h => by rw [B.Fpair1, B.Fpair1]; exact B.disjoint₁ i j h
  have hP1 := B.Ustat_pair1 hnd₀ hnd₁ h0T₀ h0T₁
  -- means and their gap
  set m₀ := ∑ i, pmfExp (leafLaw T₀) (Ustat B.pair0 B.alpha i)
  set m₁ := ∑ i, pmfExp (leafLaw T₁) (Ustat B.pair1 B.alpha i)
  have hD0 : ∫ d, B.stat k d ∂(Measure.pi fun _ : Fin k => (leafLaw T₀).toMeasure) = k * m₀ :=
    B.integral_stat k T₀ B.pair0 rfl
  have hD1' : ∫ d, B.stat k d ∂(Measure.pi fun _ : Fin k => (leafLaw T₁).toMeasure) = k * m₁ :=
    B.integral_stat k T₁ B.pair1 hP1
  have hgap : (k : ℝ) * I * g₀ ≤ k * m₀ - k * m₁ := by
    have h : (I : ℝ) * g₀ ≤ m₀ - m₁ := by
      simp only [m₀, m₁, ← Finset.sum_sub_distrib]
      calc (I : ℝ) * g₀ = ∑ _i : Fin I, g₀ := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
          B.mean_gap hgT₀ hgT₁ hnd₀ hnd₁ hg0 hΔ hβ0.le hβ i
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hkI : (0 : ℝ) ≤ k * I := by positivity
  have hfin : ∀ (T : UTree (Fin n)) (S : Set (Fin k → Fin n → Bool)),
      (Measure.pi fun _ : Fin k => (leafLaw T).toMeasure) S ≠ ⊤ := fun T S => measure_ne_top _ _
  constructor
  · -- the error under `T⁰`
    have hsub : (B.event k)ᶜ ⊆ {d | (k : ℝ) * I * g₀ / 2 ≤ -(B.stat k d - k * m₀)} := by
      intro d hd
      simp only [Battery.event, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, hD0, hD1'] at hd ⊢
      linarith
    unfold datasetLaw
    calc (Measure.pi fun _ : Fin k => (leafLaw T₀).toMeasure).real (B.event k)ᶜ
        ≤ (Measure.pi fun _ : Fin k => (leafLaw T₀).toMeasure).real
            {d | (k : ℝ) * I * g₀ / 2 ≤ -(B.stat k d - k * m₀)} := measureReal_mono hsub (hfin _ _)
      _ ≤ Real.exp (-l * (k * I * g₀ / 2)) * ∫ d, Real.exp (l * -(B.stat k d - k * m₀))
            ∂(Measure.pi fun _ : Fin k => (leafLaw T₀).toMeasure) := pi_real_le_exp _ _ _ _ hl0
      _ ≤ Real.exp (-l * (k * I * g₀ / 2)) * Real.exp (k * (I * (|l| * Real.exp (-f * γt) +
            l ^ 2 / 2 + (Real.exp |l| - 1) * Real.exp (-f * ((γt + 1) / 2 : ℕ))))) := by
          gcongr
          have hint : (fun d => Real.exp (l * -(B.stat k d - k * m₀))) = fun d =>
              Real.exp (-l * ((∑ j, ∑ i, Ustat B.pair0 B.alpha i (d j)) - k * m₀)) := by
            funext d; rw [B.stat_eq]; ring_nf
          rw [hint]
          exact integral_exp_centred_le B.pair0 B.alpha γt hfT₀ hf0.le hnd₀ hL₀ B.alpha_pm hS hF0 l
              k
      _ ≤ Real.exp (-(g₀ ^ 2 / 16) * k * I) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp
  · -- the error under `T#`
    have hsub : B.event k ⊆ {d | (k : ℝ) * I * g₀ / 2 ≤ B.stat k d - k * m₁} := by
      intro d hd
      simp only [Battery.event, Set.mem_ofPred_eq, hD0, hD1'] at hd ⊢
      linarith
    unfold datasetLaw
    calc (Measure.pi fun _ : Fin k => (leafLaw T₁).toMeasure).real (B.event k)
        ≤ (Measure.pi fun _ : Fin k => (leafLaw T₁).toMeasure).real
            {d | (k : ℝ) * I * g₀ / 2 ≤ B.stat k d - k * m₁} := measureReal_mono hsub (hfin _ _)
      _ ≤ Real.exp (-l * (k * I * g₀ / 2)) * ∫ d, Real.exp (l * (B.stat k d - k * m₁))
            ∂(Measure.pi fun _ : Fin k => (leafLaw T₁).toMeasure) := pi_real_le_exp _ _ _ _ hl0
      _ ≤ Real.exp (-l * (k * I * g₀ / 2)) * Real.exp (k * (I * (|l| * Real.exp (-f * γt) +
            l ^ 2 / 2 + (Real.exp |l| - 1) * Real.exp (-f * ((γt + 1) / 2 : ℕ))))) := by
          gcongr
          have hint : (fun d => Real.exp (l * (B.stat k d - k * m₁))) = fun d =>
              Real.exp (-(-l) * ((∑ j, ∑ i, Ustat B.pair1 B.alpha i (d j)) - k * m₁)) := by
            funext d; rw [B.stat_eq, hP1]; ring_nf
          rw [hint]
          have := integral_exp_centred_le B.pair1 B.alpha γt hfT₁ hf0.le hnd₁ hL₁ B.alpha_pm hS1
            hF1 (-l) k
          rwa [abs_neg, neg_sq] at this
      _ ≤ Real.exp (-(g₀ ^ 2 / 16) * k * I) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp

end Main

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
