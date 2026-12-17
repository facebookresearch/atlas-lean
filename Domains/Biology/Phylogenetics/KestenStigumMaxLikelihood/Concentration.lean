/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Defs
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Hoeffding bounds for empirical means of i.i.d. samples

For `k` i.i.d. samples from a probability mass function `p` on a finite type, a function `h`
with values in `[-1, 1]` has empirical sum `∑ᵢ h(ωᵢ)` within `k ε` of `k E_p[h]` except with
probability at most `2 e^{-k ε² / 2}`.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MeasureTheory ProbabilityTheory

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

theorem integral_toMeasure_eq_pmfExp (p : PMF α) (h : α → ℝ) :
    ∫ a, h a ∂p.toMeasure = pmfExp p h := by
  rw [PMF.integral_eq_sum]
  simp [pmfExp, smul_eq_mul]

/- **Hoeffding upper tail.** For `k` i.i.d. samples from `p` and `h` with values in
`[-1, 1]`, the probability that `∑ᵢ (h(ωᵢ) - E_p[h]) ≥ k ε` is at most `e^{-k ε² / 2}`. -/
theorem pi_upper_tail (p : PMF α) (h : α → ℝ) (hh : ∀ a, h a ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin k => p.toMeasure).real
        {ω | (k : ℝ) * ε ≤ ∑ i, (h (ω i) - pmfExp p h)} ≤ Real.exp (-(k : ℝ) * ε ^ 2 / 2) := by
  set μ : Measure (Fin k → α) := Measure.pi fun _ : Fin k => p.toMeasure
  have hmeas : ∀ i : Fin k, AEMeasurable (fun a : α => h a - pmfExp p h) p.toMeasure :=
    fun _ => (measurable_of_finite _).aemeasurable
  have hind : iIndepFun (fun (i : Fin k) (ω : Fin k → α) => h (ω i) - pmfExp p h) μ :=
    iIndepFun_pi (X := fun _ (a : α) => h a - pmfExp p h) hmeas
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      HasSubgaussianMGF (fun ω : Fin k → α => h (ω i) - pmfExp p h) 1 μ := by
    intro i _
    have hb : ∀ᵐ ω ∂μ, h (ω i) ∈ Set.Icc (-1 : ℝ) 1 := ae_of_all _ fun ω => hh (ω i)
    have hm : AEMeasurable (fun ω : Fin k → α => h (ω i)) μ :=
      ((measurable_of_finite h).comp (measurable_pi_apply i)).aemeasurable
    have H := hasSubgaussianMGF_of_mem_Icc hm hb
    have hint : μ[fun ω => h (ω i)] = pmfExp p h := by
      rw [integral_comp_eval (μ := fun _ : Fin k => p.toMeasure)
        (measurable_of_finite h).aestronglyMeasurable, integral_toMeasure_eq_pmfExp]
    rw [hint] at H
    convert H using 1
    norm_num
  have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub
    (mul_nonneg (Nat.cast_nonneg k) hε)
  refine this.trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  · congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast, mul_one]
    field_simp

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem pmfExp_neg (p : PMF α) (h : α → ℝ) : pmfExp p (fun a => -h a) = -pmfExp p h := by
  simp [pmfExp, Finset.sum_neg_distrib]

/- **Two-sided Hoeffding bound.** For `k` i.i.d. samples from `p` and `h` with values in
`[-1, 1]`, the probability that `|∑ᵢ (h(ωᵢ) - E_p[h])| ≥ k ε` is at most `2 e^{-k ε² / 2}`. -/
theorem pi_abs_tail (p : PMF α) (h : α → ℝ) (hh : ∀ a, h a ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin k => p.toMeasure).real
        {ω | (k : ℝ) * ε ≤ |∑ i, (h (ω i) - pmfExp p h)|} ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 2 / 2) := by
  have hh' : ∀ a, -h a ∈ Set.Icc (-1 : ℝ) 1 := fun a =>
    ⟨by linarith [(hh a).2], by linarith [(hh a).1]⟩
  have hU := pi_upper_tail p h hh k hε
  have hL := pi_upper_tail p (fun a => -h a) hh' k hε
  rw [pmfExp_neg] at hL
  have hsub : {ω : Fin k → α | (k : ℝ) * ε ≤ |∑ i, (h (ω i) - pmfExp p h)|} ⊆
      {ω | (k : ℝ) * ε ≤ ∑ i, (h (ω i) - pmfExp p h)} ∪
        {ω | (k : ℝ) * ε ≤ ∑ i, (-h (ω i) - -pmfExp p h)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs'.mp hω with h1 | h1
    · right
      have : ∑ i, (-h (ω i) - -pmfExp p h) = -∑ i, (h (ω i) - pmfExp p h) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this]; linarith
    · left; exact h1
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/- The empirical correlation `(1/k) ∑ᵢ σ_x(ωᵢ) σ_y(ωᵢ)` of the spins at `x` and `y` over `k`
samples. -/
noncomputable def empCorr {X : Type*} {k : ℕ} (ω : Fin k → (X → Bool)) (x y : X) : ℝ :=
  (∑ i, spin (ω i x) * spin (ω i y)) / k

theorem spin_mul_spin_mem_Icc (b c : Bool) : spin b * spin c ∈ Set.Icc (-1 : ℝ) 1 := by
  cases b <;> cases c <;> norm_num [spin]

theorem abs_pmfExp_spin_mul_le {X : Type*} [Fintype X] [DecidableEq X] (p : PMF (X → Bool))
    (x y : X) :
    |pmfExp p (fun s => spin (s x) * spin (s y))| ≤ 1 := by
  rw [abs_le]
  have h1 := sum_toReal_pmf p
  constructor
  · calc (-1 : ℝ) = ∑ s, (p s).toReal * (-1) := by rw [← Finset.sum_mul, h1]; ring
      _ ≤ _ := Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (spin_mul_spin_mem_Icc _ _).1 ENNReal.toReal_nonneg
  · calc pmfExp p (fun s => spin (s x) * spin (s y)) ≤ ∑ s, (p s).toReal * 1 :=
          Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (spin_mul_spin_mem_Icc _ _).2 ENNReal.toReal_nonneg
      _ = 1 := by rw [← Finset.sum_mul, h1, one_mul]

/- **Concentration of an empirical correlation.** For `k ≥ 1` samples from `p`, the empirical
correlation of `x` and `y` is within `ε` of its expectation except with probability at most
`2 e^{-k ε² / 2}`. -/
theorem empCorr_tail {X : Type*} [Fintype X] [DecidableEq X] (p : PMF (X → Bool)) (x y : X)
    {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin k => p.toMeasure).real
        {ω | ε ≤ |empCorr ω x y - pmfExp p (fun s => spin (s x) * spin (s y))|} ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 2 / 2) := by
  refine le_trans (measureReal_mono ?_) (pi_abs_tail p (fun s => spin (s x) * spin (s y))
    (fun s => spin_mul_spin_mem_Icc _ _) k hε)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have : empCorr ω x y - pmfExp p (fun s => spin (s x) * spin (s y)) =
      (∑ i, (spin (ω i x) * spin (ω i y) - pmfExp p (fun s => spin (s x) * spin (s y)))) / k := by
    rw [empCorr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [this, abs_div, abs_of_pos hk', le_div_iff₀ hk'] at hω
  linarith

theorem abs_empCorr_le {X : Type*} {k : ℕ} (ω : Fin k → (X → Bool)) (x y : X) :
    |empCorr ω x y| ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [empCorr]
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [empCorr, abs_div, abs_of_pos hk', div_le_one hk']
  calc |∑ i, spin (ω i x) * spin (ω i y)| ≤ ∑ i : Fin k, |spin (ω i x) * spin (ω i y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ => abs_le.mpr
        ⟨(spin_mul_spin_mem_Icc _ _).1, (spin_mul_spin_mem_Icc _ _).2⟩
    _ = k := by simp

/- The quartet statistic `ρ̂(a,b) ρ̂(c,d) - ρ̂(a,c) ρ̂(b,d)` of `k` samples. -/
noncomputable def quartetStat {X : Type*} {k : ℕ} (ω : Fin k → (X → Bool)) (a b c d : X) : ℝ :=
  empCorr ω a b * empCorr ω c d - empCorr ω a c * empCorr ω b d

/- The population value `ρ(a,b) ρ(c,d) - ρ(a,c) ρ(b,d)` of the quartet statistic under `p`. -/
noncomputable def quartetVal {X : Type*} [Fintype X] [DecidableEq X] (p : PMF (X → Bool))
    (a b c d : X) : ℝ :=
  pmfExp p (fun s => spin (s a) * spin (s b)) * pmfExp p (fun s => spin (s c) * spin (s d)) -
    pmfExp p (fun s => spin (s a) * spin (s c)) * pmfExp p (fun s => spin (s b) * spin (s d))

private theorem abs_mul_sub_mul_le {x x' y y' : ℝ} (hy : |y| ≤ 1) (hx' : |x'| ≤ 1) :
    |x * y - x' * y'| ≤ |x - x'| + |y - y'| := by
  have : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [this]
  calc |(x - x') * y + x' * (y - y')| ≤ |(x - x') * y| + |x' * (y - y')| := abs_add_le _ _
    _ = |x - x'| * |y| + |x'| * |y - y'| := by rw [abs_mul, abs_mul]
    _ ≤ |x - x'| * 1 + 1 * |y - y'| := by gcongr
    _ = _ := by ring

/- **Concentration of the quartet statistic.** For `k ≥ 1` samples from `p`, the quartet
statistic is within `4 ε` of its population value except with probability at most
`8 e^{-k ε² / 2}`. -/
theorem quartetStat_tail {X : Type*} [Fintype X] [DecidableEq X] (p : PMF (X → Bool))
    (a b c d : X) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin k => p.toMeasure).real
        {ω | 4 * ε ≤ |quartetStat ω a b c d - quartetVal p a b c d|} ≤
      8 * Real.exp (-(k : ℝ) * ε ^ 2 / 2) := by
  set E := fun x y => pmfExp p (fun s => spin (s x) * spin (s y))
  set B := fun x y => {ω : Fin k → (X → Bool) | ε ≤ |empCorr ω x y - E x y|}
  have hsub : {ω | 4 * ε ≤ |quartetStat ω a b c d - quartetVal p a b c d|} ⊆
      B a b ∪ B c d ∪ B a c ∪ B b d := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hne
    push Not at hne
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hne
    simp only [B, Set.mem_ofPred_eq, not_le] at h1 h2 h3 h4
    have k1 := abs_mul_sub_mul_le (x := empCorr ω a b) (y := empCorr ω c d) (y' := E c d)
      (abs_empCorr_le ω c d) (abs_pmfExp_spin_mul_le p a b)
    have k2 := abs_mul_sub_mul_le (x := empCorr ω a c) (y := empCorr ω b d) (y' := E b d)
      (abs_empCorr_le ω b d) (abs_pmfExp_spin_mul_le p a c)
    have : quartetStat ω a b c d - quartetVal p a b c d =
        (empCorr ω a b * empCorr ω c d - E a b * E c d) -
          (empCorr ω a c * empCorr ω b d - E a c * E b d) := by
      simp only [quartetStat, quartetVal, E]; ring
    rw [this] at hω
    linarith [abs_sub (empCorr ω a b * empCorr ω c d - E a b * E c d)
      (empCorr ω a c * empCorr ω b d - E a c * E b d)]
  have hB : ∀ x y, (Measure.pi fun _ : Fin k => p.toMeasure).real (B x y) ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 2 / 2) := fun x y => empCorr_tail p x y hk hε
  set μ := Measure.pi fun _ : Fin k => p.toMeasure
  have u0 := measureReal_mono (μ := μ) hsub
  have u1 := measureReal_union_le (μ := μ) (B a b ∪ B c d ∪ B a c) (B b d)
  have u2 := measureReal_union_le (μ := μ) (B a b ∪ B c d) (B a c)
  have u3 := measureReal_union_le (μ := μ) (B a b) (B c d)
  linarith [hB a b, hB c d, hB a c, hB b d]

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
