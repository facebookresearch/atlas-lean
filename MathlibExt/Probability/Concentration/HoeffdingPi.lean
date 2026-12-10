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
import MathlibExt.Probability.HoeffdingBounded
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

Public helpers: the lower tail `measure_pi_le_neg_sum_sub_integral_le`; the law of one coordinate
`measure_pi_preimage_eval`; a bound on the binomial sums `∑_{0 < k < n} C(n, k) e^{-a k (n - k)}`
that a union bound over the subsets of an `n`-element set produces
(`sum_choose_mul_exp_neg_mul_mul_sub_le`); and the fact that a measure with positive mass on
`(0, ∞)` charges some interval `[a, a κ]`, `κ > 1`
(`MeasureTheory.exists_measure_Icc_mul_pos_of_measure_Ioi_pos`).

## Implementation notes

The tails are those of `MathlibExt.Probability.HoeffdingBounded` for averages of independent
variables indexed by `Fin n`, applied to the values of `f` at the coordinates in `s`, indexed by
`Fin #s` through `Finset.equivFin`: these are independent by `iIndepFun_pi`, and their means are
`E_μ f`. The form here, a sum over any finite set of coordinates of a product measure, is the one
in which a union bound over the sets of edges of a random graph uses the inequality.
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

-- The values of `f` at the coordinates in `s`, indexed by `Fin #s`, are independent.
private theorem iIndepFun_comp_equivFin {f : Ω → ℝ} (hf : Measurable f) (s : Finset ι) :
    iIndepFun (fun (k : Fin #s) (x : ι → Ω) => f (x (s.equivFin.symm k)))
      (Measure.pi fun _ : ι => μ) :=
  (iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ y => f y) fun _ => hf.aemeasurable).precomp
    (g := fun k : Fin #s => (s.equivFin.symm k : ι))
    (Subtype.val_injective.comp s.equivFin.symm.injective)

-- The centred average of these values is the centred sum over `s` divided by `#s`.
private theorem avg_sub_eq {f : Ω → ℝ} (hf : Measurable f) (s : Finset ι) (x : ι → Ω) :
    (1 / #s : ℝ) * ∑ k : Fin #s, f (x (s.equivFin.symm k)) -
        (1 / #s : ℝ) * ∑ k : Fin #s, ∫ z, f (z (s.equivFin.symm k)) ∂(Measure.pi fun _ : ι => μ) =
      (∑ c ∈ s, (f (x c) - ∫ y, f y ∂μ)) / #s := by
  simp only [integral_comp_eval hf]
  have e : ∑ k : Fin #s, f (x (s.equivFin.symm k)) = ∑ c ∈ s, f (x c) := by
    rw [← Finset.sum_coe_sort s (fun c => f (x c))]
    exact Equiv.sum_comp s.equivFin.symm (fun c : s => f (x c))
  rw [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_sub_distrib, sum_const,
    nsmul_eq_mul]
  ring

-- The bound for `#s = 0`.
private theorem le_two_mul_ofReal_exp {A : Set (ι → Ω)} (c : ℝ) :
    (Measure.pi fun _ : ι => μ) A ≤ 2 * ENNReal.ofReal (Real.exp (c / 0)) := by
  rw [div_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  exact prob_le_one.trans (by norm_num)

-- The lower tail of Hoeffding's inequality for a bounded function of the coordinates, from
-- `HoeffdingBounded.measureReal_avg_sub_le_neg_le`.
theorem measure_pi_le_neg_sum_sub_integral_le {f : Ω → ℝ} (hf : Measurable f) {a b : ℝ}
    (hfab : ∀ y, f y ∈ Set.Icc a b) (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => μ) {x | t ≤ -∑ c ∈ s, (f (x c) - ∫ y, f y ∂μ)} ≤
      ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (#s * (b - a) ^ 2))) := by
  rcases Nat.eq_zero_or_pos #s with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul, div_zero, Real.exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  have hn : (0 : ℝ) < #s := by exact_mod_cast hpos
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le
    (iIndepFun_comp_equivFin (μ := μ) hf s)
    (fun k => (hf.comp (measurable_pi_apply _)).aemeasurable)
    (fun k => ae_of_all _ fun x => hfab _) (div_nonneg ht hn.le)
  have hset : {x : ι → Ω | t ≤ -∑ c ∈ s, (f (x c) - ∫ y, f y ∂μ)} =
      {x | (1 / #s : ℝ) * ∑ k : Fin #s, f (x (s.equivFin.symm k)) -
        (1 / #s : ℝ) * ∑ k : Fin #s,
          ∫ z, f (z (s.equivFin.symm k)) ∂(Measure.pi fun _ : ι => μ) ≤ -(t / #s)} := by
    ext x
    simp only [Set.mem_ofPred_eq, avg_sub_eq hf, div_le_iff₀ hn, neg_mul,
      div_mul_cancel₀ _ hn.ne']
    constructor <;> intro h <;> linarith
  rw [hset, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
  congr 1
  field_simp

/-- **Hoeffding's inequality for a bounded function of the coordinates of a product measure.** Let
$\mu$ be a probability measure on a measurable space $\Omega$, $\iota$ a finite type,
$f : \Omega \to \mathbb{R}$ a measurable function with values in $[a, b]$ and $s$ a finite set of
indices. Under the product measure $\mu^\iota$ on $\iota \to \Omega$, for every $t \ge 0$, the set
of $x$ with $|\sum_{c \in s} (f(x_c) - \mathbb{E}_\mu f)| \ge t$ has measure at most
$2 \exp(-2 t^2 / (|s| (b - a)^2))$, where a quotient with denominator $0$ is read as $0$.

Source: W. Hoeffding, "Probability inequalities for sums of bounded random variables", J. Amer.
Statist. Assoc. 58 (1963); numbering of the preprint, Institute of Statistics Mimeo Series No. 326,
University of North Carolina at Chapel Hill (1962) (the version read), Theorem 2, inequality
(2.10), which is stated there for the upper tail of a sum of independent random variables with
values in bounded intervals, together with the remark at (1.4) that the two-sided bound follows;
the form for the coordinates of a product measure is derived here. -/
theorem measure_pi_le_abs_sum_sub_integral_le {f : Ω → ℝ} (hf : Measurable f) {a b : ℝ}
    (hfab : ∀ y, f y ∈ Set.Icc a b) (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => μ) {x | t ≤ |∑ c ∈ s, (f (x c) - ∫ y, f y ∂μ)|} ≤
      2 * ENNReal.ofReal (Real.exp (-2 * t ^ 2 / (#s * (b - a) ^ 2))) := by
  rcases Nat.eq_zero_or_pos #s with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul]
    exact le_two_mul_ofReal_exp _
  have hn : (0 : ℝ) < #s := by exact_mod_cast hpos
  have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le
    (iIndepFun_comp_equivFin (μ := μ) hf s)
    (fun k => (hf.comp (measurable_pi_apply _)).aemeasurable)
    (fun k => ae_of_all _ fun x => hfab _) (div_nonneg ht hn.le)
  have hset : {x : ι → Ω | t ≤ |∑ c ∈ s, (f (x c) - ∫ y, f y ∂μ)|} =
      {x | t / #s ≤ |(1 / #s : ℝ) * ∑ k : Fin #s, f (x (s.equivFin.symm k)) -
        (1 / #s : ℝ) * ∑ k : Fin #s,
          ∫ z, f (z (s.equivFin.symm k)) ∂(Measure.pi fun _ : ι => μ)|} := by
    ext x
    simp only [Set.mem_ofPred_eq, avg_sub_eq hf, abs_div, abs_of_pos hn,
      div_le_div_iff_of_pos_right hn]
  rw [hset, ← ofReal_measureReal]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  congr 2
  field_simp

end Hoeffding

/-! ### Union bounds over subsets -/

-- `∑_{0 < k < n} C(n, k) e^{-a k (n - k)} ≤ 4 ρ` for `a ≥ 0`, where `ρ = n e^{-a n / 2} ≤ 1 / 2`.
theorem sum_choose_mul_exp_neg_mul_mul_sub_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ)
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

end ProbabilityTheory

/-! ### Intervals of positive measure -/

namespace MeasureTheory

-- A measure with positive mass on `(0, ∞)` gives positive mass to some `[a, a κ]` with `a > 0`.
theorem exists_measure_Icc_mul_pos_of_measure_Ioi_pos {μ : Measure ℝ} (hμ : 0 < μ (Set.Ioi 0))
    {κ : ℝ} (hκ : 1 < κ) : ∃ a > 0, 0 < μ (Set.Icc a (a * κ)) := by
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

end MeasureTheory
