/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hoeffding's inequality for functions of the coordinates of a product measure

Let `μ` be a probability measure on a measurable space `Ω`, let `ι` be a finite type, and let
`f : Ω → ℝ` be measurable with values in `[a, b]`. Under the product measure `μ^ι` on `ι → Ω` the
variables `f (x c)`, `c : ι`, are independent and each has the law of `f` under `μ`, so for every
finite set `s` of indices and every `t ≥ 0` Hoeffding's inequality bounds each tail of
`∑_{c ∈ s} (f (x c) - E_μ f)` by `exp (-2 t² / (|s| (b - a)²))`.

## Main results

* `ProbabilityTheory.measure_pi_le_abs_sum_sub_integral_le`: the two-sided bound
  `2 exp (-2 t² / (|s| (b - a)²))`.

Public helpers: the upper and lower tails `measure_pi_le_sum_sub_integral_le` and
`measure_pi_le_neg_sum_sub_integral_le`; the law of one coordinate `measure_pi_preimage_eval`; a
bound on the binomial sums `∑_{0 < k < n} C(n, k) e^{-a k (n - k)}` that a union bound over the
subsets of an `n`-element set produces (`sum_choose_mul_exp_le`); and the fact that a measure with
positive mass on `(0, ∞)` charges some interval `[a, a κ]`, `κ > 1` (`exists_pos_measure_Icc`).

## Implementation notes

The tails come from Mathlib's Hoeffding inequality for sums of independent sub-Gaussian variables
(`HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`), with Hoeffding's lemma
(`hasSubgaussianMGF_of_mem_Icc`) and the independence of the coordinates of a product measure
(`iIndepFun_pi`). `MathlibExt.Probability.HoeffdingBounded` states the inequality for averages of
independent variables indexed by `Fin n`; here the variables are coordinates of a product measure
and the sum runs over any finite set of indices, the form in which a union bound over the sets of
edges of a random graph uses it.
-/

@[expose] public section

open Finset MeasureTheory

namespace ProbabilityTheory

/-! ### Hoeffding's inequality for product measures -/

section Hoeffding

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

-- The integral of a function of one coordinate under the product measure.
private theorem integral_comp_eval {f : Ω → ℝ} (hf : Measurable f) (c : ι) :
    ∫ x, f (x c) ∂(Measure.pi fun _ : ι => μ) = ∫ y, f y ∂μ := by
  have h := measurePreserving_eval (μ := fun _ : ι => μ) c
  have e := integral_map (μ := Measure.pi fun _ : ι => μ) (measurable_pi_apply c).aemeasurable
    (f := f) (by rw [h.map_eq]; exact hf.aestronglyMeasurable)
  rw [h.map_eq] at e
  exact e.symm

-- The law of one coordinate under the product measure is `μ`.
theorem measure_pi_preimage_eval {A : Set Ω} (hA : MeasurableSet A) (c : ι) :
    (Measure.pi fun _ : ι => μ) {x | x c ∈ A} = μ A :=
  (measurePreserving_eval (μ := fun _ : ι => μ) c).measure_preimage hA.nullMeasurableSet

-- The upper tail of Hoeffding's inequality for a bounded function of the coordinates.
theorem measure_pi_le_sum_sub_integral_le {f : Ω → ℝ} (hf : Measurable f) {a b : ℝ}
    (hfab : ∀ y, f y ∈ Set.Icc a b) (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => μ) {x | t ≤ ∑ c ∈ s, (f (x c) - ∫ y, f y ∂μ)} ≤
      ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (#s * (b - a) ^ 2))) := by
  set P := Measure.pi fun _ : ι => μ
  set m := ∫ y, f y ∂μ
  have hindep : iIndepFun (fun c (x : ι → Ω) => f (x c) - m) P :=
    iIndepFun_pi (X := fun _ y => f y - m) fun _ => (hf.sub_const m).aemeasurable
  have hsub : ∀ c ∈ s, HasSubgaussianMGF (fun x : ι → Ω => f (x c) - m)
      ((‖b - a‖₊ / 2) ^ 2) P := by
    intro c _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun x : ι → Ω => f (x c))
      (hf.comp (measurable_pi_apply c)).aemeasurable (ae_of_all _ fun x => hfab (x c))
    have hint : ∫ x, f (x c) ∂P = m := integral_comp_eval hf c
    rw [hint] at h
    exact h
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsub ht
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
  congr 1
  rw [sum_const, nsmul_eq_mul]
  push_cast
  rw [Real.norm_eq_abs, div_pow, sq_abs]
  have e : (2 : ℝ) * (#s * ((b - a) ^ 2 / 2 ^ 2)) = #s * (b - a) ^ 2 / 2 := by ring
  rw [e, div_div_eq_mul_div]
  ring

-- The lower tail, from the upper tail of `-f`.
theorem measure_pi_le_neg_sum_sub_integral_le {f : Ω → ℝ} (hf : Measurable f) {a b : ℝ}
    (hfab : ∀ y, f y ∈ Set.Icc a b) (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => μ) {x | t ≤ -∑ c ∈ s, (f (x c) - ∫ y, f y ∂μ)} ≤
      ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (#s * (b - a) ^ 2))) := by
  have hg : ∀ y, -f y ∈ Set.Icc (-b) (-a) := fun y =>
    ⟨neg_le_neg (hfab y).2, neg_le_neg (hfab y).1⟩
  have h := measure_pi_le_sum_sub_integral_le (μ := μ) (f := fun y => -f y) hf.neg hg s ht
  rw [show (-a - -b) ^ 2 = (b - a) ^ 2 by ring, integral_neg] at h
  refine le_trans (measure_mono fun x hx => ?_) h
  simp only [Set.mem_ofPred_eq] at hx ⊢
  have : ∑ c ∈ s, (-f (x c) - -∫ y, f y ∂μ) = -∑ c ∈ s, (f (x c) - ∫ y, f y ∂μ) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun c _ => by ring
  rw [this]
  exact hx

/-- **Hoeffding's inequality for a bounded function of the coordinates of a product measure.** Let
`μ` be a probability measure on a measurable space `Ω`, `ι` a finite type, `f : Ω → ℝ` a
measurable function with values in `[a, b]` and `s` a finite set of indices. Under the product
measure `μ^ι` on `ι → Ω`, for every `t ≥ 0`, the set of `x` with
`|∑_{c ∈ s} (f (x c) - E_μ f)| ≥ t` has measure at most `2 exp (-2 t² / (|s| (b - a)²))`, where a
quotient with denominator `0` is read as `0`.

Source: derived here, from Hoeffding's inequality for sums of independent bounded random
variables. -/
theorem measure_pi_le_abs_sum_sub_integral_le {f : Ω → ℝ} (hf : Measurable f) {a b : ℝ}
    (hfab : ∀ y, f y ∈ Set.Icc a b) (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => μ) {x | t ≤ |∑ c ∈ s, (f (x c) - ∫ y, f y ∂μ)|} ≤
      2 * ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (#s * (b - a) ^ 2))) := by
  have hsub : {x : ι → Ω | t ≤ |∑ c ∈ s, (f (x c) - ∫ y, f y ∂μ)|} ⊆
      {x | t ≤ ∑ c ∈ s, (f (x c) - ∫ y, f y ∂μ)} ∪
        {x | t ≤ -∑ c ∈ s, (f (x c) - ∫ y, f y ∂μ)} := fun x hx => by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases le_abs'.mp hx with h | h
    · right
      linarith
    · left
      exact h
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (measure_pi_le_sum_sub_integral_le hf hfab s ht)
    (measure_pi_le_neg_sum_sub_integral_le hf hfab s ht)

end Hoeffding

/-! ### Union bounds over subsets -/

-- `∑_{0 < k < n} C(n, k) e^{-a k (n - k)} ≤ 4 ρ` for `a ≥ 0`, where `ρ = n e^{-a n / 2} ≤ 1 / 2`.
theorem sum_choose_mul_exp_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ)
    (hρ : (n : ℝ) * Real.exp (-(a * n / 2)) ≤ 1 / 2) :
    ∑ k ∈ Ioo 0 n, (n.choose k : ℝ) * Real.exp (-(a * k * (n - k))) ≤
      4 * ((n : ℝ) * Real.exp (-(a * n / 2))) := by
  set ρ := (n : ℝ) * Real.exp (-(a * n / 2)) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hterm : ∀ k ∈ Ioo 0 n,
      (n.choose k : ℝ) * Real.exp (-(a * k * (n - k))) ≤ ρ ^ k + ρ ^ (n - k) := by
    intro k hk
    rw [mem_Ioo] at hk
    have hkn : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk.2.le
    rcases le_total k (n - k) with h | h
    · have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
      have hk' : (k : ℝ) ≤ n - k := by rw [← hkn]; exact_mod_cast h
      have h2 : Real.exp (-(a * k * (n - k))) ≤ Real.exp (-(a * n / 2)) ^ k := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have : (k : ℝ) * (n / 2) ≤ k * (n - k) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
          linarith
        nlinarith
      calc (n.choose k : ℝ) * Real.exp (-(a * k * (n - k)))
          ≤ (n : ℝ) ^ k * Real.exp (-(a * n / 2)) ^ k :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = ρ ^ k := by rw [hρdef, mul_pow]
        _ ≤ ρ ^ k + ρ ^ (n - k) := le_add_of_nonneg_right (pow_nonneg hρ0 _)
    · have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ (n - k) := by
        rw [← Nat.choose_symm hk.2.le]
        exact_mod_cast Nat.choose_le_pow n (n - k)
      have hk' : (n : ℝ) - k ≤ k := by rw [← hkn]; exact_mod_cast h
      have h2 : Real.exp (-(a * k * (n - k))) ≤ Real.exp (-(a * n / 2)) ^ (n - k) := by
        rw [← Real.exp_nat_mul, hkn]
        apply Real.exp_le_exp.mpr
        have : ((n : ℝ) - k) * (n / 2) ≤ (n - k) * k := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          linarith
        nlinarith
      calc (n.choose k : ℝ) * Real.exp (-(a * k * (n - k)))
          ≤ (n : ℝ) ^ (n - k) * Real.exp (-(a * n / 2)) ^ (n - k) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = ρ ^ (n - k) := by rw [hρdef, mul_pow]
        _ ≤ ρ ^ k + ρ ^ (n - k) := le_add_of_nonneg_left (pow_nonneg hρ0 _)
  have hrefl : ∑ k ∈ Ioo 0 n, ρ ^ (n - k) = ∑ k ∈ Ioo 0 n, ρ ^ k := by
    refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Ioo] at hk ⊢
      omega
    · intro k hk
      simp only [mem_Ioo] at hk ⊢
      omega
    · intro k hk
      simp only [mem_Ioo] at hk
      omega
    · intro k hk
      simp only [mem_Ioo] at hk
      omega
    · intro k _
      rfl
  have hgeom : ∑ k ∈ Ioo 0 n, ρ ^ k ≤ ρ / (1 - ρ) := by
    have e : Ioo 0 n = Ico 1 n := by
      ext k
      simp only [mem_Ioo, mem_Ico]
      omega
    rw [e]
    simpa using geom_sum_Ico_le_of_lt_one (m := 1) (n := n) hρ0 (by linarith)
  calc ∑ k ∈ Ioo 0 n, (n.choose k : ℝ) * Real.exp (-(a * k * (n - k)))
      ≤ ∑ k ∈ Ioo 0 n, (ρ ^ k + ρ ^ (n - k)) := sum_le_sum hterm
    _ = 2 * ∑ k ∈ Ioo 0 n, ρ ^ k := by rw [sum_add_distrib, hrefl]; ring
    _ ≤ 2 * (ρ / (1 - ρ)) := by linarith
    _ ≤ 4 * ρ := by
        have h1 : 0 < 1 - ρ := by linarith
        rw [mul_div_assoc', div_le_iff₀ h1]
        nlinarith

/-! ### Intervals of positive measure -/

-- A measure with positive mass on `(0, ∞)` gives positive mass to some `[a, a κ]` with `a > 0`.
theorem exists_pos_measure_Icc {μ : Measure ℝ} (hμ : 0 < μ (Set.Ioi 0)) {κ : ℝ} (hκ : 1 < κ) :
    ∃ a > 0, 0 < μ (Set.Icc a (a * κ)) := by
  by_contra h
  push Not at h
  have hsub : Set.Ioi (0 : ℝ) ⊆ ⋃ k : ℤ, Set.Icc (κ ^ k) (κ ^ k * κ) := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_mem_Ico_zpow hx hκ
    refine Set.mem_iUnion.mpr ⟨k, hk.1, ?_⟩
    rw [← zpow_add_one₀ (by linarith)]
    exact hk.2.le
  have h0 : μ (Set.Ioi 0) = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun k =>
      le_antisymm (h _ (zpow_pos (by linarith) k)) zero_le)
  exact hμ.ne' h0

end ProbabilityTheory
