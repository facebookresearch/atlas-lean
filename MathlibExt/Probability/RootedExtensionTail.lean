/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.ExtensionScan
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Probability.RootedExtensionTailStrictMonoOnAndBijOnAndTendstoScore

/-!
# Refined Poisson-binomial upper tail

The proof bounds the tail by the expected positive excess, compares this expectation with
its Poisson counterpart by convexity, and bounds the resulting series before applying Stirling
and score monotonicity.

## Main results

* `ProbabilityTheory.RootedExtension.poissonBinomialTail_le_prefactor_mul_exp_neg_rate`:
  the refined upper bound for success probabilities in `[0, 1]` with positive mean `l`
  and a relative excess `t` strictly above `switchPoint l`, at every integer cutoff
  `n ≥ (1 + t) * l`.

E. Birmelé, *Detecting local network motifs*, Electron. J. Statist. 6 (2012), 908–933,
Sections 2–3, https://doi.org/10.1214/12-EJS698.
-/

@[expose] public section

namespace ProbabilityTheory.RootedExtension

open Finset Real
open ProbabilityTheory.PoissonBinomial (rate)

private noncomputable def remainderPoly (n : ℕ) (l : ℝ) : ℝ :=
  ∑ k ∈ range n, ((n : ℝ) - 1 - k) * l ^ k / (k.factorial : ℝ)

private noncomputable def poissonStopLoss (l : ℝ) (n : ℕ) : ℝ :=
  l + 1 - n + exp (-l) * remainderPoly n l

private lemma remainderPoly_deriv (n : ℕ) (l : ℝ) :
    HasDerivAt (remainderPoly (n + 1)) (remainderPoly n l) l := by
  unfold remainderPoly
  have h := HasDerivAt.sum (fun k (_hk : k ∈ range (n + 1)) =>
    ((hasDerivAt_pow k l).const_mul ((n + 1 : ℕ) - 1 - k : ℝ)).div_const
      (k.factorial : ℝ))
  convert h using 1
  · ext x
    simp only [Finset.sum_apply]
  · rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero]
    apply sum_congr rfl
    intro k _
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    field_simp
    ring

private lemma poissonStopLoss_deriv (n : ℕ) (l : ℝ) :
    HasDerivAt (fun x => poissonStopLoss x (n + 1))
      (poissonStopLoss l n - poissonStopLoss l (n + 1)) l := by
  have h := ((hasDerivAt_id l).add_const 1).sub_const ((n + 1 : ℕ) : ℝ)
  have he := ((hasDerivAt_id l).neg.exp).mul (remainderPoly_deriv n l)
  convert h.add he using 1
  · ext x
    dsimp [poissonStopLoss]
  · dsimp [poissonStopLoss]
    push_cast
    ring

private lemma remainderPoly_second_difference (n : ℕ) (l : ℝ) :
    remainderPoly (n + 2) l - 2 * remainderPoly (n + 1) l + remainderPoly n l =
      l ^ n / (n.factorial : ℝ) := by
  unfold remainderPoly
  rw [show n + 2 = (n + 1) + 1 by omega, sum_range_succ, sum_range_succ,
    sum_range_succ]
  push_cast
  have hz : ((n : ℝ) + 1 + 1 - 1 - (n + 1)) * l ^ (n + 1) /
      ((n + 1).factorial : ℝ) = 0 := by ring
  rw [hz, add_zero]
  have hs : ((∑ k ∈ range n, ((n : ℝ) + 1 + 1 - 1 - k) * l ^ k /
      (k.factorial : ℝ)) - 2 * (∑ k ∈ range n,
        ((n : ℝ) + 1 - 1 - k) * l ^ k / (k.factorial : ℝ)) +
      (∑ k ∈ range n, ((n : ℝ) - 1 - k) * l ^ k / (k.factorial : ℝ))) = 0 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro k _
    ring
  linear_combination hs

private lemma poissonStopLoss_second_deriv (n : ℕ) (l : ℝ) :
    HasDerivAt (fun x => poissonStopLoss x (n + 1) - poissonStopLoss x (n + 2))
      (exp (-l) * l ^ n / (n.factorial : ℝ)) l := by
  have h := (poissonStopLoss_deriv n l).sub (poissonStopLoss_deriv (n + 1) l)
  convert h using 1
  dsimp [poissonStopLoss]
  push_cast
  have hpoly := remainderPoly_second_difference n l
  linear_combination -(exp (-l)) * hpoly

private lemma poissonStopLoss_convex (n : ℕ) :
    ConvexOn ℝ (Set.Ici 0) (fun l => poissonStopLoss l n) := by
  rcases n with _ | (_ | n)
  · have hd (l : ℝ) : HasDerivAt (fun x => poissonStopLoss x 0) 1 l := by
      simpa [poissonStopLoss, remainderPoly] using (hasDerivAt_id l).add_const 1
    exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x _ => (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  · have hd (l : ℝ) : HasDerivAt (fun x => poissonStopLoss x 1) 1 l := by
      convert (hasDerivAt_id l).add_const (0 : ℝ) using 1
      ext x
      simp [poissonStopLoss, remainderPoly]
    exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x _ => (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  · exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
      (fun x _ => (poissonStopLoss_deriv (n + 1) x).continuousAt.continuousWithinAt)
      (fun x _ => (poissonStopLoss_deriv (n + 1) x).hasDerivWithinAt)
      (fun x _ => (poissonStopLoss_second_deriv n x).hasDerivWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := interior_subset hx
        positivity)

private lemma poissonStopLoss_bernoulli (n : ℕ) (q p : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p) :
    (1 - p) * poissonStopLoss q (n + 1) + p * poissonStopLoss q n ≤
      poissonStopLoss (q + p) (n + 1) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have h := (poissonStopLoss_convex (n + 1)).le_slope_of_hasDerivAt hq
      (add_nonneg hq hp) (by linarith) (poissonStopLoss_deriv n q)
    simp only [slope, vsub_eq_sub, smul_eq_mul, ← div_eq_inv_mul] at h
    rw [le_div_iff₀ (by linarith : 0 < q + p - q)] at h
    nlinarith

private lemma expectation_cons {m : ℕ} (a : ℝ) (q : Fin m → ℝ) (g : ℕ → ℝ) :
    (∑ j ∈ range (m + 2), g j * poissonBinomialPMF (Fin.cons a q) j) =
      (1 - a) * (∑ j ∈ range (m + 1), g j * poissonBinomialPMF q j) +
        a * (∑ j ∈ range (m + 1), g (j + 1) * poissonBinomialPMF q j) := by
  rw [show m + 2 = (m + 1) + 1 by omega, sum_range_succ', poissonBinomialPMF_cons_zero]
  simp_rw [poissonBinomialPMF_cons_succ, mul_add]
  rw [sum_add_distrib]
  have hs : (∑ j ∈ range (m + 1), g (j + 1) * poissonBinomialPMF q (j + 1)) +
      g 0 * poissonBinomialPMF q 0 = ∑ j ∈ range (m + 1), g j * poissonBinomialPMF q j := by
    rw [← sum_range_succ' (fun j => g j * poissonBinomialPMF q j), sum_range_succ,
      poissonBinomialPMF_eq_zero_of_lt _ (by omega : m < m + 1), mul_zero, add_zero]
  simp_rw [mul_left_comm (g _) a, mul_left_comm (g _) (1 - a)]
  rw [← mul_sum, ← mul_sum]
  linear_combination (1 - a) * hs

private noncomputable def binomialStopLoss {m : ℕ} (p : Fin m → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), max ((j : ℝ) + 1 - n) 0 * poissonBinomialPMF p j

private lemma binomialStopLoss_cons {m : ℕ} (a : ℝ) (q : Fin m → ℝ) (n : ℕ) :
    binomialStopLoss (Fin.cons a q) (n + 1) =
      (1 - a) * binomialStopLoss q (n + 1) + a * binomialStopLoss q n := by
  unfold binomialStopLoss
  rw [expectation_cons]
  congr 2
  apply sum_congr rfl
  intro j _
  congr 2
  push_cast
  ring

private lemma binomialStopLoss_cons_zero {m : ℕ} (a : ℝ) (q : Fin m → ℝ) :
    binomialStopLoss (Fin.cons a q) 0 = binomialStopLoss q 0 + a := by
  unfold binomialStopLoss
  rw [expectation_cons]
  simp only [Nat.cast_zero, sub_zero]
  simp_rw [max_eq_left (by positivity : (0 : ℝ) ≤ (_ : ℕ) + 1)]
  have he : (∑ j ∈ range (m + 1), ((j + 1 : ℕ) + 1 : ℝ) * poissonBinomialPMF q j) =
      (∑ j ∈ range (m + 1), ((j : ℝ) + 1) * poissonBinomialPMF q j) + 1 := by
    simp only [Nat.cast_add, Nat.cast_one, add_mul, sum_add_distrib, one_mul,
      sum_poissonBinomialPMF]
  rw [he]
  ring

private lemma poissonStopLoss_zero (n : ℕ) :
    poissonStopLoss 0 n = max (1 - (n : ℝ)) 0 := by
  rcases n with _ | n
  · simp [poissonStopLoss, remainderPoly]
  · simp [poissonStopLoss, remainderPoly, sum_range_succ', zero_pow]

private lemma binomialStopLoss_le_poisson {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    binomialStopLoss p n ≤ poissonStopLoss (∑ j, p j) n := by
  induction m generalizing n with
  | zero => simp [binomialStopLoss, poissonBinomialPMF, poissonStopLoss_zero]
  | succ m ih =>
    rw [← Fin.cons_self_tail p]
    have hq : ∀ j, Fin.tail p j ∈ Set.Icc (0 : ℝ) 1 := fun j => hp j.succ
    have hq0 : 0 ≤ ∑ j, Fin.tail p j := sum_nonneg fun j _ => (hq j).1
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    cases n with
    | zero =>
      rw [binomialStopLoss_cons_zero]
      have h := ih (Fin.tail p) hq 0
      simpa [poissonStopLoss, remainderPoly, add_comm, add_left_comm, add_assoc] using
        add_le_add_right h (p 0)
    | succ n =>
      rw [binomialStopLoss_cons]
      calc
        _ ≤ (1 - p 0) * poissonStopLoss (∑ j, Fin.tail p j) (n + 1) +
          p 0 * poissonStopLoss (∑ j, Fin.tail p j) n :=
          add_le_add (mul_le_mul_of_nonneg_left (ih _ hq (n + 1)) (sub_nonneg.mpr (hp 0).2))
            (mul_le_mul_of_nonneg_left (ih _ hq n) (hp 0).1)
        _ ≤ _ := by
          rw [add_comm (p 0)]
          exact poissonStopLoss_bernoulli n _ _ hq0 (hp 0).1

private lemma poissonStopLoss_series (l : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => (k + 1 : ℝ) * exp (-l) * l ^ (n + k) /
      ((n + k).factorial : ℝ)) (poissonStopLoss l n) := by
  have he : HasSum (fun k : ℕ => l ^ k / (k.factorial : ℝ)) (exp l) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp l
  have hm : HasSum (fun k : ℕ => (k : ℝ) * l ^ k / (k.factorial : ℝ)) (l * exp l) := by
    have hshift : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * l ^ (k + 1) /
        ((k + 1).factorial : ℝ)) (l * exp l) := by
      convert he.mul_left l using 1
      ext k
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
    have h := (hasSum_nat_add_iff
      (f := fun k : ℕ => (k : ℝ) * l ^ k / (k.factorial : ℝ)) 1).mp hshift
    simpa only [sum_range_one, Nat.cast_zero, zero_mul, zero_div, add_zero] using h
  have hf : HasSum (fun k : ℕ => ((k : ℝ) + 1 - n) * exp (-l) * l ^ k /
      (k.factorial : ℝ)) (l + 1 - n) := by
    convert (hm.add (he.mul_left (1 - (n : ℝ)))).mul_left (exp (-l)) using 1
    · ext k
      ring
    · have hc : exp (-l) * exp l = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      calc
        _ = 1 * (l + 1 - n) := by ring
        _ = (exp (-l) * exp l) * (l + 1 - n) := by rw [hc]
        _ = _ := by ring
  have hshift : HasSum (fun k : ℕ => (((k + n : ℕ) : ℝ) + 1 - n) * exp (-l) *
      l ^ (k + n) / ((k + n).factorial : ℝ))
      (l + 1 - n - ∑ k ∈ range n, ((k : ℝ) + 1 - n) * exp (-l) * l ^ k /
        (k.factorial : ℝ)) :=
    (hasSum_nat_add_iff
      (f := fun k : ℕ => ((k : ℝ) + 1 - n) * exp (-l) * l ^ k /
        (k.factorial : ℝ)) n).mpr (by simpa only [sub_add_cancel] using hf)
  have hlow : (∑ k ∈ range n, ((k : ℝ) + 1 - n) * exp (-l) * l ^ k /
      (k.factorial : ℝ)) = -exp (-l) * remainderPoly n l := by
    unfold remainderPoly
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  rw [hlow] at hshift
  convert hshift using 1
  · ext k
    simp only [Nat.add_comm k n, Nat.cast_add]
    ring
  · dsimp [poissonStopLoss]
    ring

private lemma poissonBinomialTail_le_stopLoss {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    poissonBinomialTail p n ≤ binomialStopLoss p n := by
  unfold poissonBinomialTail binomialStopLoss
  calc
    _ ≤ ∑ j ∈ Icc n m, max ((j : ℝ) + 1 - n) 0 * poissonBinomialPMF p j := by
      apply sum_le_sum
      intro j hj
      have hjn : (n : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
      have hweight : 1 ≤ max ((j : ℝ) + 1 - n) 0 :=
        (by linarith : 1 ≤ (j : ℝ) + 1 - n).trans (le_max_left _ _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hweight
        (poissonBinomialPMF_nonneg hp j)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2))
      (fun j _ _ => mul_nonneg (le_max_right _ _) (poissonBinomialPMF_nonneg hp j))

private lemma poisson_series_le_factorial (l : ℝ) (hl : 0 < l) (n : ℕ)
    (hn : 2 * l < n) :
    (∑' k : ℕ, (k + 1 : ℝ) * exp (-l) * l ^ (n + k) / ((n + k).factorial : ℝ)) ≤
      exp (-l) * l ^ n / (n.factorial : ℝ) * ((n : ℝ) / (n - 2 * l)) := by
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity : (0 : ℝ) < 2 * l) hn
  have hnl : 0 < (n : ℝ) - l := by linarith
  have hr : 0 ≤ l / n := by positivity
  have hr1 : l / n < 1 := (div_lt_one hn0).mpr (by linarith)
  have hdom (k : ℕ) :
      (k + 1 : ℝ) * exp (-l) * l ^ (n + k) / ((n + k).factorial : ℝ) ≤
        (exp (-l) * l ^ n / (n.factorial : ℝ)) * ((k + 1 : ℝ) * (l / n) ^ k) := by
    have hf : (n.factorial : ℝ) * (n : ℝ) ^ k ≤ ((n + k).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left n.factorial
        (Nat.pow_le_pow_left (Nat.le_succ n) k)).trans
          (Nat.factorial_mul_pow_le_factorial (m := n) (n := k))
    calc _ ≤ (k + 1 : ℝ) * exp (-l) * l ^ (n + k) /
          ((n.factorial : ℝ) * (n : ℝ) ^ k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hf
      _ = _ := by rw [pow_add, div_pow]; ring
  have hnorm : ‖l / n‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr]
  have hgeom : HasSum (fun k : ℕ => (k + 1 : ℝ) * (l / n) ^ k)
      (1 / (1 - l / n) ^ 2) := by
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] using
      hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm
  have hg := hgeom.mul_left (exp (-l) * l ^ n / (n.factorial : ℝ))
  have hs := hg.summable.of_nonneg_of_le (fun k => by positivity) hdom
  have hsum := hs.tsum_le_tsum hdom hg.summable
  rw [hg.tsum_eq] at hsum
  have hratio : 1 / (1 - l / n) ^ 2 ≤ (n : ℝ) / (n - 2 * l) := by
    have hd : 0 < (n : ℝ) - 2 * l := by linarith
    have hd' : 0 < 1 - l / n := by linarith
    apply (div_le_div_iff₀ (sq_pos_of_pos hd') hd).mpr
    field_simp
    nlinarith
  exact hsum.trans (mul_le_mul_of_nonneg_left hratio (by positivity))

private lemma stirling_prefactor_bound (l : ℝ) (hl : 0 < l) (n : ℕ)
    (hn : 2 * l < n) (hs : switchPoint l < excess l n) :
    exp (-l) * l ^ n / (n.factorial : ℝ) * ((n : ℝ) / (n - 2 * l)) ≤
      prefactor l (excess l n) * exp (-rate l (excess l n)) := by
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity : (0 : ℝ) < 2 * l) hn
  have hd : (0 : ℝ) < n - 2 * l := sub_pos.mpr hn
  have hsn : (0 : ℝ) < sqrt (2 * π * n) := by positivity
  have hsl : (0 : ℝ) < sqrt l := by positivity
  have hsqn : (sqrt (n : ℝ)) ^ 2 = n := sq_sqrt hn0.le
  have hsql : (sqrt l) ^ 2 = l := sq_sqrt hl.le
  have hu : 1 + excess l n = n / l := by
    unfold excess
    field_simp
    ring
  have hrate : -rate l (excess l n) = (n : ℝ) * log (l / (n / exp 1)) - l := by
    rw [rate, hu, log_div (ne_of_gt hn0) (ne_of_gt hl),
      log_div (ne_of_gt hl) (ne_of_gt (by positivity : (0 : ℝ) < n / exp 1)),
      log_div (ne_of_gt hn0) (exp_ne_zero _), log_exp]
    unfold excess
    field_simp
    ring
  have hexp : exp (-rate l (excess l n)) =
      exp (-l) * (l / (n / exp 1)) ^ n := by
    rw [hrate, sub_eq_add_neg, exp_add, exp_nat_mul,
      exp_log (by positivity : 0 < l / (n / exp 1))]
    ring
  have hden : (0 : ℝ) < sqrt (2 * π * n) * (n / exp 1) ^ n := by positivity
  have hfrac : exp (-l) * l ^ n / (n.factorial : ℝ) ≤
      exp (-rate l (excess l n)) / sqrt (2 * π * n) := by
    calc _ ≤ exp (-l) * l ^ n / (sqrt (2 * π * n) * (n / exp 1) ^ n) :=
        div_le_div_of_nonneg_left (by positivity) hden (Stirling.le_factorial_stirling n)
      _ = _ := by
        simp only [hexp, div_pow, mul_div_assoc, div_div]
        congr 1
        ring
  have hpre : prefactor l (excess l n) =
      (n : ℝ) / (sqrt (2 * π * n) * (n - 2 * l)) := by
    rw [prefactor, ite_eq_right (not_le.mpr hs)]
    have hnum : excess l n + 1 = n / l := by linarith [hu]
    have hex : excess l n - 1 = (n - 2 * l) / l := by
      unfold excess
      field_simp
      ring
    rw [hnum, hex, sqrt_div hn0.le, sqrt_mul (by positivity : 0 ≤ 2 * π),
      sqrt_mul (by positivity : 0 ≤ 2 * π)]
    field_simp
    nlinarith
  calc _ ≤ (exp (-rate l (excess l n)) / sqrt (2 * π * n)) *
        ((n : ℝ) / (n - 2 * l)) :=
      mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = _ := by rw [hpre]; field_simp

/-- **Refined Poisson-binomial upper tail beyond the switch point.** The large-deviation branch of
the refined finite-sum bound. Let $S$ be the sum of finitely many independent Bernoulli variables
with success probabilities $p_j\in[0,1]$ and mean $l=\sum_j p_j>0$. Set
$s(l)=1+(1+\sqrt{1+16\pi l})/(4\pi l)$. For $t>s(l)$, write $I(l,t)=l((1+t)\log(1+t)-t)$. Every
nonnegative integer $n\ge(1+t)l$ satisfies
$\Pr(S\ge n)\le \frac{\sqrt{1+t}}{(t-1)\sqrt{2\pi l}}\exp(-I(l,t))$. This includes the rounded-up
cutoff and is trivial beyond the number of trials. An additive total-variation error bound does
not imply this multiplicative refinement. -/
public theorem poissonBinomialTail_le_prefactor_mul_exp_neg_rate {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (hl : 0 < ∑ j, p j) (t : ℝ) (ht : switchPoint (∑ j, p j) < t)
    (n : ℕ) (hn : (1 + t) * (∑ j, p j) ≤ n) :
    poissonBinomialTail p n ≤ prefactor (∑ j, p j) t * exp (-rate (∑ j, p j) t)
    := by
  let l := ∑ j, p j
  change poissonBinomialTail p n ≤ prefactor l t * exp (-rate l t)
  change 0 < l at hl
  change switchPoint l < t at ht
  change (1 + t) * l ≤ n at hn
  have hquot : 0 < (1 + sqrt (1 + 16 * π * l)) / (4 * π * l) := by
    positivity
  have ht1 : 1 < t := by
    unfold switchPoint at ht
    linarith
  have hpos (s : ℝ) (hs : t ≤ s) : 0 < prefactor l s := by
    rw [prefactor, ite_eq_right (not_le.mpr (ht.trans_le hs))]
    have hs1 : 1 < s := ht1.trans_le hs
    positivity
  by_cases hmn : m < n
  · rw [poissonBinomialTail, Finset.Icc_eq_empty (not_le.mpr hmn), Finset.sum_empty]
    exact mul_nonneg (hpos t le_rfl).le (exp_pos _).le
  · let u := excess l n
    have htu : t ≤ u := by
      dsimp [u, excess]
      rw [le_div_iff₀ hl]
      linarith
    have hu : switchPoint l < u := ht.trans_le htu
    have hn2 : 2 * l < n := by nlinarith
    have hfinite : poissonBinomialTail p n ≤
        exp (-l) * l ^ n / (n.factorial : ℝ) * ((n : ℝ) / (n - 2 * l)) := by
      calc
        poissonBinomialTail p n ≤ binomialStopLoss p n := poissonBinomialTail_le_stopLoss p hp n
        _ ≤ poissonStopLoss l n := binomialStopLoss_le_poisson p hp n
        _ = ∑' k : ℕ, (k + 1 : ℝ) * exp (-l) * l ^ (n + k) /
            ((n + k).factorial : ℝ) := (poissonStopLoss_series l n).tsum_eq.symm
        _ ≤ _ := poisson_series_le_factorial l hl n hn2
    have hcutBound : poissonBinomialTail p n ≤ prefactor l u * exp (-rate l u) :=
      hfinite.trans (stirling_prefactor_bound l hl n hn2 hu)
    have hexp (s : ℝ) (hs : t ≤ s) :
        prefactor l s * exp (-rate l s) = exp (-score l s) := by
      rw [score, neg_sub, sub_eq_add_neg, exp_add, exp_log (hpos s hs)]
    have hscore : score l t ≤ score l u :=
      (strictMonoOn_and_bijOn_and_tendsto_score l hl).1.monotoneOn
        (zero_lt_one.trans ht1) (zero_lt_one.trans (ht1.trans_le htu)) htu
    calc poissonBinomialTail p n ≤ prefactor l u * exp (-rate l u) := hcutBound
      _ = exp (-score l u) := hexp u htu
      _ ≤ exp (-score l t) := exp_le_exp.mpr (neg_le_neg hscore)
      _ = prefactor l t * exp (-rate l t) := (hexp t le_rfl).symm

end ProbabilityTheory.RootedExtension
