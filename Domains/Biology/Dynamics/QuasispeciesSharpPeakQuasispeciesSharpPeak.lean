/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.QuasispeciesSharpPeak
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.Independence.Process.Basic
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import MathlibExt.Probability.BinomialPoissonLimit
import MathlibExt.Probability.CompoundSum
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Quasispecies distribution of the sharp-peak Galton–Watson process

This module proves `quasispecies_sharp_peak`, Theorem 1 of J. Dalmau's paper: the sharp-peak
Galton–Watson process survives with positive probability, on survival the frequency of each
Hamming class converges almost surely to a deterministic limit, and along the long-genome
regime `ℓ → ∞`, `q → 0`, `ℓq → a` these limits tend to `0` when `σe^{-a} ≤ 1` and to the
quasispecies weights when `σe^{-a} > 1`.

## Proof outline

* The limits are the Hamming-class masses of the left Perron eigenvector `x` of the mean
  matrix `A(u,v) = σ_u M(u,v)`; their behaviour along the sequence comes from writing `x` as a
  discounted sum of the mutation kernel powers.
* For one process, independence of the offspring of a generation from the past gives the
  conditional mean `A` and a conditional variance linear in the population size.
* With a positive right eigenvector `y` and Perron root `r > 1`, the increments of
  `⟨X n, y⟩ / r^n` and of each coordinate of `X n / r^n` are summable almost surely.
* A contraction argument for the normalized coordinates `X n v / (r^n x v)` shows that they
  share the limit `W / ⟨x, y⟩`, where `W` is the martingale limit.
* Borel–Cantelli shows the population size tends to infinity on survival, and a Markov bound
  then shows `W > 0` almost surely on survival; an `L¹` bound on the tail of the martingale
  gives a positive survival probability.

## References

* J. Dalmau, *The distribution of the quasispecies for a Galton–Watson process on the sharp
  peak landscape*, Journal of Applied Probability 53(2) (2016), 606–613,
  <https://doi.org/10.1017/jpr.2016.25>; arXiv:1411.4488v4, Theorem 1.
-/

@[expose] public section

namespace WantedExt.Biology.QuasispeciesSharpPeakWanted

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.Dynamics.QuasispeciesSharpPeak
open scoped BigOperators ENNReal Matrix Polynomial

private theorem mutationKernel_pos {κ ℓ : ℕ} (hκ : 2 ≤ κ) {q : ℝ}
    (hq : 0 < q ∧ q < 1) (u v : Genotype κ ℓ) :
    0 < mutationKernel κ ℓ q u v := by
  have hκ' : 0 < (κ : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith
  apply Finset.prod_pos
  intro i _
  unfold mutationProb
  split_ifs
  · exact sub_pos.mpr hq.2
  · exact div_pos hq.1 hκ'

private theorem mutationKernel_nonneg {κ ℓ : ℕ} (hκ : 2 ≤ κ) {q : ℝ}
    (hq : q ∈ Set.Icc 0 1) (u v : Genotype κ ℓ) :
    0 ≤ mutationKernel κ ℓ q u v := by
  apply Finset.prod_nonneg
  intro i _
  unfold mutationProb
  have hκ' : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  split_ifs
  · exact sub_nonneg.mpr hq.2
  · exact div_nonneg hq.1 (by linarith)

private theorem sum_mutationProb {κ : ℕ} (hκ : 2 ≤ κ) (q : ℝ) (a : Fin κ) :
    ∑ b, mutationProb κ q a b = 1 := by
  have hκ' : (κ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < κ := by exact_mod_cast (show 1 < κ by omega)
    linarith
  simp only [mutationProb]
  rw [Finset.sum_ite]
  have heq : Finset.univ.filter (fun b : Fin κ => a = b) = {a} := by
    ext b
    simp [eq_comm]
  have hne : Finset.univ.filter (fun b : Fin κ => ¬a = b) = Finset.univ.erase a := by
    ext b
    simp [ne_comm]
  rw [heq, hne, Finset.sum_singleton, Finset.sum_const, Finset.card_erase_of_mem (by simp)]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  field_simp
  ring

private theorem sum_mutationKernel {κ ℓ : ℕ} (hκ : 2 ≤ κ)
    (q : ℝ) (u : Genotype κ ℓ) :
    ∑ v, mutationKernel κ ℓ q u v = 1 := by
  unfold mutationKernel
  rw [← Fintype.prod_sum]
  simp [sum_mutationProb hκ]

private theorem mutationKernel_genFun {κ ℓ : ℕ} (hκ : 2 ≤ κ)
    (q : ℝ) (u : Genotype κ ℓ) {R : Type*} [CommSemiring R] (F : ℝ →+* R) (t : R) :
    (∑ v, F (mutationKernel κ ℓ q u v) * t ^ hammingDist u v) =
      (F (1 - q) + F q * t) ^ ℓ := by
  have hmark (v : Genotype κ ℓ) :
      (∏ i, if u i ≠ v i then t else 1) = t ^ hammingDist u v := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rfl
  have hsite (a : Fin κ) :
      (∑ b, F (mutationProb κ q a b) * (if a ≠ b then t else 1)) =
        F (1 - q) + F q * t := by
    let s := Finset.univ.erase a
    have hpartition (f : Fin κ → R) : (∑ b, f b) = f a + ∑ b ∈ s, f b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hself : F (mutationProb κ q a a) * (if a ≠ a then t else 1) = F (1 - q) := by
      simp [mutationProb]
    have hrow := sum_mutationProb hκ q a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), mutationProb, ite_eq_left rfl] at hrow
    have hoff : (∑ b ∈ s, mutationProb κ q a b) = q := by
      change (∑ b ∈ Finset.univ.erase a, mutationProb κ q a b) = q
      linarith
    rw [hpartition]
    rw [hself]
    congr 1
    calc
      (∑ b ∈ s, F (mutationProb κ q a b) * (if a ≠ b then t else 1)) =
          ∑ b ∈ s, F (mutationProb κ q a b) * t := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [ite_eq_left ((Finset.mem_erase.1 hb).1.symm)]
      _ = F q * t := by rw [← Finset.sum_mul, ← map_sum, hoff]
  calc
    (∑ v, F (mutationKernel κ ℓ q u v) * t ^ hammingDist u v) =
        ∑ v : Genotype κ ℓ, ∏ i,
          F (mutationProb κ q (u i) (v i)) * (if u i ≠ v i then t else 1) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← hmark v, mutationKernel, map_prod, ← Finset.prod_mul_distrib]
    _ = (F (1 - q) + F q * t) ^ ℓ := by
      rw [← Fintype.prod_sum (fun (i : Fin ℓ) (b : Fin κ) =>
        F (mutationProb κ q (u i) b) * (if u i ≠ b then t else 1))]
      simp only [hsite, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem sum_mutationKernel_hammingClass {κ ℓ : ℕ} (hκ : 2 ≤ κ)
    (q : ℝ) (w : Genotype κ ℓ) {k : ℕ} (hk : k ≤ ℓ) :
    (∑ v ∈ hammingClass κ ℓ w k, mutationKernel κ ℓ q w v) =
      (ℓ.choose k : ℝ) * q ^ k * (1 - q) ^ (ℓ - k) := by
  let C := Polynomial.C (R := ℝ)
  let X : ℝ[X] := Polynomial.X
  have hterm (i : ℕ) :
      ((C q * X) ^ i * C (1 - q) ^ (ℓ - i) * (ℓ.choose i : ℝ[X])).coeff k =
        if k = i then (ℓ.choose i : ℝ) * q ^ i * (1 - q) ^ (ℓ - i) else 0 := by
    have hi : (C q * X) ^ i * C (1 - q) ^ (ℓ - i) * (ℓ.choose i : ℝ[X]) =
        C ((ℓ.choose i : ℝ) * q ^ i * (1 - q) ^ (ℓ - i)) * X ^ i := by
      simp only [mul_pow, map_mul, map_pow, map_natCast]
      ring
    rw [hi, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> ring
  have h := congrArg (fun P : ℝ[X] => P.coeff k) (mutationKernel_genFun hκ q w C X)
  change (∑ v, C (mutationKernel κ ℓ q w v) * X ^ hammingDist w v).coeff k =
    ((C (1 - q) + C q * X) ^ ℓ).coeff k at h
  rw [add_comm (C (1 - q)), add_pow] at h
  simp only [Polynomial.finsetSum_coeff, hterm] at h
  rw [Finset.sum_eq_single k] at h
  · simp only [ite_true] at h
    rw [← h, hammingClass, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    rw [hammingDist_comm w v]
    change _ = (Polynomial.C (mutationKernel κ ℓ q w v) *
      Polynomial.X ^ hammingDist v w).coeff k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hv : hammingDist v w = k
    · simp [hv]
    · simp [hv, Ne.symm hv]
  · intro b _ hb
    rw [ite_eq_right hb.symm]
  · intro hn
    exact (hn (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).elim

private noncomputable def mutationAfter (κ : ℕ) (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => q + (1 - (κ : ℝ) / ((κ : ℝ) - 1) * q) * mutationAfter κ q n

private theorem mutationProb_comp {κ : ℕ} (hκ : 2 ≤ κ) (q p : ℝ) (a b : Fin κ) :
    (∑ c, mutationProb κ q a c * mutationProb κ p c b) =
      mutationProb κ (q + (1 - (κ : ℝ) / ((κ : ℝ) - 1) * q) * p) a b := by
  have hκ' : (κ : ℝ) - 1 ≠ 0 := by
    have hc : (1 : ℝ) < κ := by exact_mod_cast (show 1 < κ by omega)
    linarith
  have hsite (s : ℝ) (i j : Fin κ) :
      mutationProb κ s i j =
        (if i = j then 1 - (κ : ℝ) / ((κ : ℝ) - 1) * s else 0) + s / ((κ : ℝ) - 1) := by
    unfold mutationProb
    split_ifs
    · field_simp
      ring
    · rw [zero_add]
  simp only [hsite, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hab : a = b
  · subst b
    simp only [ite_true]
    field_simp
    ring
  · simp only [hab, ite_false]
    field_simp
    ring

private theorem mutationKernel_pow {κ ℓ : ℕ} (hκ : 2 ≤ κ) (q : ℝ) (n : ℕ) :
    (Matrix.of (mutationKernel κ ℓ q)) ^ n =
      Matrix.of (mutationKernel κ ℓ (mutationAfter κ q n)) := by
  induction n with
  | zero =>
    apply Matrix.ext
    intro u v
    rw [pow_zero, Matrix.one_apply]
    change (if u = v then 1 else 0) = mutationKernel κ ℓ (mutationAfter κ q 0) u v
    by_cases huv : u = v
    · subst v
      simp [mutationAfter, mutationKernel, mutationProb]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 huv
      rw [ite_eq_right huv, mutationKernel]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [mutationAfter, mutationProb, hi]
  | succ n ih =>
    apply Matrix.ext
    intro u v
    rw [pow_succ', ih]
    change (∑ x : Genotype κ ℓ, (∏ i, mutationProb κ q (u i) (x i)) *
        (∏ i, mutationProb κ (mutationAfter κ q n) (x i) (v i))) =
      mutationKernel κ ℓ (mutationAfter κ q (n + 1)) u v
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin ℓ) (x : Fin κ) =>
      mutationProb κ q (u i) x * mutationProb κ (mutationAfter κ q n) x (v i))]
    exact Finset.prod_congr rfl fun i _ => mutationProb_comp hκ q (mutationAfter κ q n) (u i) (v i)

private theorem mutationAfter_mem {κ : ℕ} (hκ : 2 ≤ κ) {q : ℝ} (hq : 0 < q ∧ q < 1)
    (n : ℕ) : mutationAfter κ q n ∈ Set.Ico 0 1 := by
  have hκ' : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hden : 0 < (κ : ℝ) - 1 := by linarith
  have hq' : 0 ≤ q / ((κ : ℝ) - 1) ∧ q / ((κ : ℝ) - 1) ≤ 1 :=
    ⟨div_nonneg hq.1.le hden.le, (div_le_one hden).2 (by linarith [hq.2])⟩
  induction n with
  | zero => exact ⟨le_rfl, zero_lt_one⟩
  | succ n ih =>
    let p := mutationAfter κ q n
    have hp : 0 ≤ p ∧ p < 1 := ih
    have hnext : mutationAfter κ q (n + 1) =
        (1 - p) * q + p * (1 - q / ((κ : ℝ) - 1)) := by
      change q + (1 - (κ : ℝ) / ((κ : ℝ) - 1) * q) * p = _
      field_simp
      ring
    rw [hnext]
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.le) hq.1.le)
      (mul_nonneg hp.1 (sub_nonneg.mpr hq'.2)), ?_⟩
    have hlt := mul_lt_mul_of_pos_left hq.2 (sub_pos.mpr hp.2)
    have hle := mul_le_mul_of_nonneg_left (show 1 - q / ((κ : ℝ) - 1) ≤ 1 by
      linarith [hq'.1]) hp.1
    linarith

private theorem mutationAfter_mono {κ : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hc : 0 ≤ 1 - (κ : ℝ) / ((κ : ℝ) - 1) * q) :
    Monotone (mutationAfter κ q) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => simpa [mutationAfter] using hq
  | succ n ih =>
    simp only [mutationAfter]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ih hc) _

private theorem tendsto_length_mul_mutationAfter (κ : ℕ) {a : ℝ}
    {ℓ : ℕ → ℕ} {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun j => (ℓ j : ℝ) * q j) atTop (𝓝 a)) (n : ℕ) :
    Tendsto (fun j => (ℓ j : ℝ) * mutationAfter κ (q j) n) atTop (𝓝 ((n : ℝ) * a)) := by
  induction n with
  | zero => simp [mutationAfter]
  | succ n ih =>
    have hc : Tendsto (fun j => 1 - (κ : ℝ) / ((κ : ℝ) - 1) * q j) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hq.const_mul ((κ : ℝ) / ((κ : ℝ) - 1)))
    convert hℓq.add (hc.mul ih) using 1
    · ext j
      rw [mutationAfter]
      ring
    · rw [Nat.cast_succ]
      congr 1
      ring

private theorem tendsto_mutationAfter (κ : ℕ) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (n : ℕ) : Tendsto (fun j => mutationAfter κ (q j) n) atTop (𝓝 0) := by
  induction n with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    have hc : Tendsto (fun j => 1 - (κ : ℝ) / ((κ : ℝ) - 1) * q j) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hq.const_mul ((κ : ℝ) / ((κ : ℝ) - 1)))
    simpa only [mutationAfter, mul_zero, add_zero] using hq.add (hc.mul ih)

private noncomputable def mutationClassWeight {κ ℓ : ℕ} (q : ℝ) (w : Genotype κ ℓ)
    (i k : ℕ) : ℝ :=
  ∑ v ∈ hammingClass κ ℓ w k, mutationKernel κ ℓ (mutationAfter κ q (i + 1)) w v

private theorem mutationClassWeight_mem {κ ℓ : ℕ} (hκ : 2 ≤ κ) {q : ℝ}
    (hq : 0 < q ∧ q < 1) (w : Genotype κ ℓ) (i k : ℕ) :
    mutationClassWeight q w i k ∈ Set.Icc 0 1 := by
  have hp := mutationAfter_mem hκ hq (i + 1)
  have hnn := mutationKernel_nonneg hκ ⟨hp.1, hp.2.le⟩ w
  refine ⟨Finset.sum_nonneg fun v _ => hnn v, ?_⟩
  calc
    mutationClassWeight q w i k ≤ ∑ v, mutationKernel κ ℓ (mutationAfter κ q (i + 1)) w v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hnn v
    _ = 1 := sum_mutationKernel hκ _ _

private theorem tendsto_mutationClassWeight {κ : ℕ} (hκ : 2 ≤ κ) {a : ℝ} (ha : 0 ≤ a)
    {ℓ : ℕ → ℕ} {q : ℕ → ℝ} (hℓ : Tendsto ℓ atTop atTop) (hq : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun j => (ℓ j : ℝ) * q j) atTop (𝓝 a)) (hqm : ∀ j, 0 < q j ∧ q j < 1)
    (w : ∀ j, Genotype κ (ℓ j)) (i k : ℕ) :
    Tendsto (fun j => mutationClassWeight (q j) (w j) i k) atTop
      (𝓝 (Real.exp (-((i + 1 : ℕ) : ℝ) * a) * (((i + 1 : ℕ) : ℝ) * a) ^ k / k.factorial)) := by
  let p : ℕ → ℝ := fun j => mutationAfter κ (q j) (i + 1)
  have hp (j : ℕ) : p j ∈ Set.Icc 0 1 :=
    let h := mutationAfter_mem hκ (hqm j) (i + 1)
    ⟨h.1, h.2.le⟩
  let b : ℝ := ((i + 1 : ℕ) : ℝ) * a
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have h := ProbabilityTheory.tendsto_binomial_real_singleton_poisson
    (N := ℓ) (p := fun j => ⟨p j, hp j⟩) (r := Real.toNNReal b)
    (tendsto_mutationAfter κ hq (i + 1))
    (by simpa only [Real.coe_toNNReal b hb] using
      tendsto_length_mul_mutationAfter κ hq hℓq (i + 1)) k
  simp only [ProbabilityTheory.binomial_real_singleton,
    ProbabilityTheory.poissonMeasure_real_singleton, Real.coe_toNNReal b hb] at h
  rw [neg_mul]
  refine h.congr' ?_
  filter_upwards [hℓ.eventually_ge_atTop k] with j hj
  exact (sum_mutationKernel_hammingClass hκ _ _ hj).symm

private theorem mutationClassWeight_le_exp {κ ℓ : ℕ} (hκ : 2 ≤ κ) {q : ℝ}
    (hq : 0 < q ∧ q < 1) (w : Genotype κ ℓ) (i k : ℕ) :
    mutationClassWeight q w i k ≤
      Real.exp ((k : ℝ) - (1 - Real.exp (-1)) * (ℓ : ℝ) * mutationAfter κ q (i + 1)) := by
  let p := mutationAfter κ q (i + 1)
  let t := Real.exp (-1)
  have hpt : 0 ≤ 1 - p + p * t := by
    have hp := mutationAfter_mem hκ hq (i + 1)
    exact add_nonneg (sub_nonneg.mpr hp.2.le) (mul_nonneg hp.1 (Real.exp_pos _).le)
  have hweighted : mutationClassWeight q w i k * t ^ k ≤
      ∑ v, mutationKernel κ ℓ p w v * t ^ hammingDist w v := by
    unfold mutationClassWeight
    rw [Finset.sum_mul]
    have hterm (v : Genotype κ ℓ) (hv : v ∈ hammingClass κ ℓ w k) :
        hammingDist w v = k := by
      rw [hammingDist_comm]
      exact (Finset.mem_filter.1 hv).2
    calc
      _ = ∑ v ∈ hammingClass κ ℓ w k, mutationKernel κ ℓ p w v * t ^ hammingDist w v := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [hterm v hv]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro v _ _
        have hp := mutationAfter_mem hκ hq (i + 1)
        exact mul_nonneg (mutationKernel_nonneg hκ ⟨hp.1, hp.2.le⟩ _ _)
          (by dsimp [t]; positivity)
  have he := mutationKernel_genFun hκ p w (RingHom.id ℝ) t
  simp only [RingHom.id_apply] at he
  rw [he] at hweighted
  have hk : t ^ k = Real.exp (-(k : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hk, Real.exp_neg, ← div_eq_mul_inv] at hweighted
  calc
    mutationClassWeight q w i k ≤ (1 - p + p * t) ^ ℓ * Real.exp (k : ℝ) :=
      (div_le_iff₀ (Real.exp_pos _)).1 hweighted
    _ ≤ Real.exp (-(1 - t) * p) ^ ℓ * Real.exp (k : ℝ) := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpt ?_ _) (Real.exp_pos _).le
      rw [show 1 - p + p * t = 1 - (1 - t) * p by ring]
      simpa only [neg_mul] using Real.one_sub_le_exp_neg ((1 - t) * p)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp only [p, t]
      ring

private theorem eventually_mutationClassWeight_le {κ : ℕ} (hκ : 2 ≤ κ) {a : ℝ} (ha : 0 < a)
    {ℓ : ℕ → ℕ} {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun j => (ℓ j : ℝ) * q j) atTop (𝓝 a)) (hqm : ∀ j, 0 < q j ∧ q j < 1)
    (w : ∀ j, Genotype κ (ℓ j)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ j in atTop, ∀ i ≥ N, mutationClassWeight (q j) (w j) i k ≤ ε := by
  let c := 1 - Real.exp (-1)
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.2 (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt (((k : ℝ) - Real.log ε) / (c * a))
  have hlimit : Real.exp ((k : ℝ) - c * (((N + 1 : ℕ) : ℝ) * a)) < ε := by
    conv_rhs => rw [← Real.exp_log hε]
    apply Real.exp_lt_exp.2
    have h := (div_lt_iff₀ (mul_pos hc ha)).1 hN
    push_cast
    nlinarith [mul_pos hc ha]
  have he := Real.continuous_exp.continuousAt.tendsto.comp
    (((tendsto_length_mul_mutationAfter κ hq hℓq (N + 1)).const_mul c).const_sub (k : ℝ))
  have hcq : Tendsto (fun j => 1 - (κ : ℝ) / ((κ : ℝ) - 1) * q j) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hq.const_mul ((κ : ℝ) / ((κ : ℝ) - 1)))
  refine ⟨N, ?_⟩
  filter_upwards [he.eventually_lt_const hlimit, (tendsto_order.1 hcq).1 0 zero_lt_one]
    with j hj hjq i hi
  have hmono := mutationAfter_mono (hqm j).1.le hjq.le
    (Nat.succ_le_succ hi)
  apply (mutationClassWeight_le_exp hκ (hqm j) (w j) i k).trans
  apply le_of_lt
  refine lt_of_le_of_lt (Real.exp_le_exp.2 ?_) hj
  rw [mul_assoc]
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)) hc.le) _

private theorem exists_sharpPeak_eigenvectors {κ ℓ : ℕ} (hκ : 2 ≤ κ) {σ q : ℝ}
    (hσ : 1 < σ) (hq : 0 < q ∧ q < 1) (w : Genotype κ ℓ) :
    ∃ r : ℝ, ∃ x y : Genotype κ ℓ → ℝ, 1 < r ∧ r ≤ σ ∧
      (∀ u, 0 < x u) ∧ (∀ u, 0 < y u) ∧ (∑ u, x u) = 1 ∧ r = 1 + (σ - 1) * x w ∧
      (∀ v, ∑ u, x u * (fitness σ w u * mutationKernel κ ℓ q u v) = r * x v) ∧
      (∀ u, ∑ v, (fitness σ w u * mutationKernel κ ℓ q u v) * y v = r * y u) := by
  classical
  let A : Matrix (Genotype κ ℓ) (Genotype κ ℓ) ℝ :=
    fun u v => fitness σ w u * mutationKernel κ ℓ q u v
  have hA : ∀ u v, 0 < A u v := by
    intro u v
    apply mul_pos _ (mutationKernel_pos hκ hq u v)
    unfold fitness
    split_ifs
    · exact zero_lt_one.trans hσ
    · exact one_pos
  let : Nonempty (Genotype κ ℓ) := ⟨w⟩
  have hirr : A.IsIrreducible :=
    (Matrix.isIrreducible_iff_exists_pow_pos fun u v => (hA u v).le).2
      fun u v => ⟨1, one_pos, by simpa only [pow_one] using hA u v⟩
  obtain ⟨r, y, -, hy, hyr, -⟩ := hirr.perron_frobenius
  obtain ⟨r', z, -, hz, hzr', -⟩ := hirr.transpose.perron_frobenius
  rw [Matrix.mulVec_transpose] at hzr'
  have hzy : 0 < z ⬝ᵥ y := Finset.sum_pos (fun u _ => mul_pos (hz u) (hy u)) Finset.univ_nonempty
  have hrr : r = r' := by
    apply mul_right_cancel₀ hzy.ne'
    calc
      r * (z ⬝ᵥ y) = z ⬝ᵥ (A *ᵥ y) := by rw [hyr, dotProduct_smul]; rfl
      _ = (z ᵥ* A) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
      _ = r' * (z ⬝ᵥ y) := by rw [hzr', smul_dotProduct]; rfl
  have hzr : z ᵥ* A = r • z := hrr.symm ▸ hzr'
  let C : ℝ := ∑ u, z u
  have hC : 0 < C := Finset.sum_pos (fun u _ => hz u) Finset.univ_nonempty
  let x : Genotype κ ℓ → ℝ := fun u => z u / C
  have hx : ∀ u, 0 < x u := fun u => div_pos (hz u) hC
  have hxsum : (∑ u, x u) = 1 := by
    simp only [x, ← Finset.sum_div]
    exact div_self hC.ne'
  have hxeq : ∀ v, ∑ u, x u * A u v = r * x v := by
    intro v
    have hv := congrFun hzr v
    change (∑ u, z u * A u v) = r * z v at hv
    simp only [x, div_mul_eq_mul_div, ← Finset.sum_div, hv]
    exact mul_div_assoc _ _ _
  have hr : r = ∑ u, x u * fitness σ w u := by
    calc
      r = ∑ v, r * x v := by rw [← Finset.mul_sum, hxsum, mul_one]
      _ = ∑ v, ∑ u, x u * A u v := Finset.sum_congr rfl fun v _ => (hxeq v).symm
      _ = ∑ u, x u * fitness σ w u := by
        rw [Finset.sum_comm]
        simp only [A, ← mul_assoc, ← Finset.mul_sum, sum_mutationKernel hκ, mul_one]
  have hr' : r = 1 + (σ - 1) * x w := by
    rw [hr]
    have hf : ∀ u, x u * fitness σ w u = x u + if u = w then (σ - 1) * x w else 0 := by
      intro u
      by_cases hu : u = w
      · subst u
        simp only [fitness, ite_true]
        ring
      · simp [fitness, hu]
    simp only [hf, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hxsum]
  refine ⟨r, x, y, ?_, ?_, hx, hy, hxsum, hr', hxeq, fun u => congrFun hyr u⟩
  · linarith [mul_pos (sub_pos.mpr hσ) (hx w)]
  · have hxw : x w ≤ 1 := hxsum ▸ Finset.single_le_sum (fun u _ => (hx u).le)
      (Finset.mem_univ w)
    rw [hr']
    nlinarith [mul_le_mul_of_nonneg_left hxw (sub_nonneg.mpr hσ.le)]

private theorem summable_discount {r : ℝ} (hr : 1 < r) :
    Summable fun i : ℕ => (r⁻¹) ^ (i + 1) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  simpa only [pow_succ] using
    (summable_geometric_of_lt_one (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr)).mul_right r⁻¹

private theorem tsum_discount {r : ℝ} (hr : 1 < r) :
    (∑' i : ℕ, (r⁻¹) ^ (i + 1)) = (r - 1)⁻¹ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  simp only [pow_succ', tsum_mul_left,
    tsum_geometric_of_lt_one (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr)]
  field_simp

private theorem summable_discounted {r : ℝ} (hr : 1 < r) {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    Summable fun i => p i * r⁻¹ ^ (i + 1) :=
  (summable_discount hr).of_nonneg_of_le
    (fun i => mul_nonneg (hp i).1 (pow_nonneg (by positivity) _))
    (fun i => mul_le_of_le_one_left (pow_nonneg (by positivity) _) (hp i).2)

private theorem eigenvector_eq_discounted_kernel {κ ℓ : ℕ} (hκ : 2 ≤ κ) {σ q r : ℝ}
    (hq : 0 < q ∧ q < 1) (hr : 1 < r) (w : Genotype κ ℓ)
    (x : Genotype κ ℓ → ℝ) (hx : ∀ v, 0 ≤ x v) (hxs : (∑ v, x v) = 1)
    (hrx : r = 1 + (σ - 1) * x w)
    (heigen : ∀ v, ∑ u, x u * (fitness σ w u * mutationKernel κ ℓ q u v) = r * x v)
    (s : Finset (Genotype κ ℓ)) :
    (∑ v ∈ s, x v) = (r - 1) * ∑' i : ℕ,
      (∑ v ∈ s, mutationKernel κ ℓ (mutationAfter κ q (i + 1)) w v) * r⁻¹ ^ (i + 1) := by
  let M := Matrix.of (mutationKernel κ ℓ q)
  have hMpow (n : ℕ) : M ^ n = Matrix.of (mutationKernel κ ℓ (mutationAfter κ q n)) :=
    mutationKernel_pow hκ q n
  have hpows (n : ℕ) : ∀ u v, 0 ≤ (M ^ n) u v := by
    rw [hMpow]
    have hp := mutationAfter_mem hκ hq n
    exact mutationKernel_nonneg hκ ⟨hp.1, hp.2.le⟩
  have hrows (n : ℕ) (u : Genotype κ ℓ) : (∑ v, (M ^ n) u v) = 1 := by
    rw [hMpow]
    exact sum_mutationKernel hκ _ _
  have hlhs (v : Genotype κ ℓ) : (x ᵥ* M) v + (r - 1) * M w v = r * x v := by
    change (∑ u, x u * M u v) + (r - 1) * M w v = _
    rw [← heigen v]
    change _ = ∑ u, x u * (fitness σ w u * M u v)
    have hf (u : Genotype κ ℓ) :
        x u * (fitness σ w u * M u v) =
          x u * M u v + if u = w then ((σ - 1) * x w) * M w v else 0 := by
      by_cases hu : u = w
      · subst u
        simp only [fitness, ite_true]
        ring
      · simp [fitness, hu]
    simp only [hf, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hrx]
    ring
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hstart : x = r⁻¹ • (x ᵥ* M) + ((r - 1) * r⁻¹) • M w := by
    funext v
    change x v = r⁻¹ * (x ᵥ* M) v + (r - 1) * r⁻¹ * M w v
    calc
      x v = r⁻¹ * (r * x v) := by rw [← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
      _ = _ := by rw [← hlhs v]; ring
  have hrowMul (n : ℕ) : M w ᵥ* M ^ n = (M ^ (n + 1)) w := by
    rw [pow_succ']
    rfl
  have hrec (n : ℕ) :
      x ᵥ* M ^ n = r⁻¹ • (x ᵥ* M ^ (n + 1)) + ((r - 1) * r⁻¹) • (M ^ (n + 1)) w := by
    have h := congrArg (fun z => z ᵥ* M ^ n) hstart
    simp only [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul] at h
    rw [← pow_succ', hrowMul] at h
    exact h
  let z : ℕ → ℝ := fun n => ∑ v ∈ s, (x ᵥ* M ^ n) v
  let p : ℕ → ℝ := fun i => ∑ v ∈ s, (M ^ (i + 1)) w v
  have hz (n : ℕ) : z n ∈ Set.Icc 0 1 := by
    have hnn (v : Genotype κ ℓ) : 0 ≤ (x ᵥ* M ^ n) v :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hx u) (hpows n u v)
    refine ⟨Finset.sum_nonneg fun v _ => hnn v, ?_⟩
    calc
      z n ≤ ∑ v, (x ᵥ* M ^ n) v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hnn v
      _ = 1 := by
        change (∑ v, ∑ u, x u * (M ^ n) u v) = 1
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hrows, mul_one, hxs]
  have hp (i : ℕ) : p i ∈ Set.Icc 0 1 := by
    refine ⟨Finset.sum_nonneg fun v _ => hpows (i + 1) w v, ?_⟩
    simpa only [p, hrows] using
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun v _ _ => hpows (i + 1) w v) :
        (∑ v ∈ s, (M ^ (i + 1)) w v) ≤ ∑ v, (M ^ (i + 1)) w v)
  have hzrec (n : ℕ) : z n = r⁻¹ * z (n + 1) + (r - 1) * r⁻¹ * p n := by
    simpa only [z, p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] using congrArg (fun Z : Genotype κ ℓ → ℝ => ∑ v ∈ s, Z v) (hrec n)
  have hfinite (n : ℕ) : z 0 =
      r⁻¹ ^ n * z n + (r - 1) * ∑ i ∈ Finset.range n, p i * r⁻¹ ^ (i + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        z 0 = r⁻¹ ^ n * z n + (r - 1) * ∑ i ∈ Finset.range n, p i * r⁻¹ ^ (i + 1) := ih
        _ = _ := by rw [hzrec n, Finset.sum_range_succ, pow_succ]; ring
  have hvanish : Tendsto (fun n => r⁻¹ ^ n * z n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (pow_nonneg (inv_nonneg.mpr hr0.le) _) (hz n).1)
      (fun n => mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr hr0.le) _) (hz n).2) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr)
  have h := hvanish.add (((summable_discounted hr hp).hasSum.tendsto_sum_nat).const_mul (r - 1))
  rw [zero_add] at h
  have hconst : Tendsto (fun _ : ℕ => z 0) atTop
      (𝓝 ((r - 1) * ∑' i, p i * r⁻¹ ^ (i + 1))) :=
    h.congr fun n => (hfinite n).symm
  have hz0 := tendsto_nhds_unique tendsto_const_nhds hconst
  have hzorig : z 0 = ∑ v ∈ s, x v := by
    simp only [z, pow_zero, Matrix.vecMul_one]
  rw [hzorig] at hz0
  simpa only [p, hMpow, Matrix.of_apply] using hz0

-- The discount can be held fixed while the return probabilities converge.
private theorem tendsto_discounted_returns {r b : ℝ} (hr : 1 < r) (hb : b ∈ Set.Ioo 0 1)
    {p : ℕ → ℕ → ℝ} (hp : ∀ j i, p j i ∈ Set.Icc 0 1)
    (hlim : ∀ i : ℕ, Tendsto (fun j => p j i) atTop (𝓝 (b ^ (i + 1)))) :
    Tendsto (fun j => ∑' i, p j i * r⁻¹ ^ (i + 1)) atTop (𝓝 (b / (r - b))) := by
  have hbr : 0 ≤ b / r := div_nonneg hb.1.le (by positivity)
  have hbr' : b / r < 1 := (div_lt_one (by positivity)).2 (hb.2.trans hr)
  have heq : (∑' i : ℕ, b ^ (i + 1) * r⁻¹ ^ (i + 1)) = b / (r - b) := by
    simp only [← mul_pow, ← div_eq_mul_inv]
    simp only [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hbr hbr']
    field_simp
  rw [← heq]
  apply tendsto_tsum_of_dominated_convergence (summable_discount hr)
    (fun i => (hlim i).mul_const _)
  exact Eventually.of_forall fun j i => by
    have hi : 0 ≤ r⁻¹ ^ (i + 1) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp j i).1 hi)]
    exact mul_le_of_le_one_left hi (hp j i).2

private theorem tendsto_perron_root {σ b : ℝ} (hσ : 1 < σ) (hb : b ∈ Set.Ioo 0 1)
    {r : ℕ → ℝ} (hr : ∀ j, 1 < r j)
    {p : ℕ → ℕ → ℝ} (hp : ∀ j i, p j i ∈ Set.Icc 0 1)
    (hdiag : ∀ j, σ * p j 0 ≤ r j)
    (hlim : ∀ i : ℕ, Tendsto (fun j => p j i) atTop (𝓝 (b ^ (i + 1))))
    (hreturn : ∀ j, (∑' i, p j i * (r j)⁻¹ ^ (i + 1)) = (σ - 1)⁻¹) :
    Tendsto r atTop (𝓝 (max 1 (σ * b))) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro s hs
    rcases lt_max_iff.1 hs with hs | hs
    · exact Eventually.of_forall fun j => hs.trans (hr j)
    · have h := (hlim 0).const_mul σ
      simp only [zero_add, pow_one] at h
      filter_upwards [(tendsto_order.1 h).1 s hs] with j hj
      exact hj.trans_le (hdiag j)
  · intro s hs
    have hs1 : 1 < s := (le_max_left _ _).trans_lt hs
    have hsb : σ * b < s := (le_max_right _ _).trans_lt hs
    have hbound : b / (s - b) < (σ - 1)⁻¹ := by
      rw [← one_div]
      apply (div_lt_div_iff₀ (sub_pos.mpr (hb.2.trans hs1)) (sub_pos.mpr hσ)).2
      linarith
    filter_upwards [(tendsto_discounted_returns hs1 hb hp hlim).eventually_lt_const hbound]
      with j hj
    by_contra! hij
    have hle : (∑' i, p j i * (r j)⁻¹ ^ (i + 1)) ≤ ∑' i, p j i * s⁻¹ ^ (i + 1) := by
      apply Summable.tsum_le_tsum _ (summable_discounted (hr j) (hp j))
        (summable_discounted hs1 (hp j))
      intro i
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt (zero_lt_one.trans (hr j))))
          (inv_anti₀ (zero_lt_one.trans hs1) hij) _)
        (hp j i).1
    exact (not_le.mpr hj) ((hreturn j) ▸ hle)

private theorem tendsto_discounted_class_at_one {r : ℕ → ℝ} (hr : ∀ j, 1 < r j)
    (hlim : Tendsto r atTop (𝓝 1)) {p : ℕ → ℕ → ℝ} (hp : ∀ j i, p j i ∈ Set.Icc 0 1)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ᶠ j in atTop, ∀ i ≥ N, p j i ≤ ε) :
    Tendsto (fun j => (r j - 1) * ∑' i, p j i * (r j)⁻¹ ^ (i + 1)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := htail (ε / 2) (by positivity)
  have hsmall : Tendsto (fun j => (r j - 1) * N) atTop (𝓝 0) := by
    simpa using (hlim.sub_const 1).mul_const (N : ℝ)
  filter_upwards [hN, hsmall.eventually_lt_const (show 0 < ε / 2 by positivity)] with j hj hsmallj
  let d : ℕ → ℝ := fun i => (r j)⁻¹ ^ (i + 1)
  have hd : ∀ i, 0 ≤ d i := fun i => pow_nonneg (by have := hr j; positivity) _
  have hd1 : ∀ i, d i ≤ 1 := fun i =>
    pow_le_one₀ (by have := hr j; positivity) (inv_lt_one_of_one_lt₀ (hr j)).le
  have hs : Summable d := summable_discount (hr j)
  have hfinite : HasSum (fun i : ℕ => if i < N then (1 : ℝ) else 0) N := by
    have h : HasSum (fun i : ℕ => if i < N then (1 : ℝ) else 0)
        (∑ i ∈ Finset.range N, if i < N then (1 : ℝ) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => ite_eq_right (fun h => hi (Finset.mem_range.2 h)))
    convert h using 1
    rw [Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.1 hi))]
    simp
  have hsum : (∑' i, p j i * d i) ≤ (N : ℝ) + ε / 2 * (r j - 1)⁻¹ := by
    calc
      (∑' i, p j i * d i) ≤ ∑' i, ((if i < N then 1 else 0) + ε / 2 * d i) := by
        apply Summable.tsum_le_tsum _ (summable_discounted (hr j) (hp j))
          (hfinite.summable.add (hs.mul_left _))
        intro i
        split_ifs with hi
        · have h := mul_le_of_le_one_left (hd i) (hp j i).2
          linarith [hd1 i, mul_nonneg (show 0 ≤ ε / 2 by positivity) (hd i)]
        · rw [zero_add]
          exact mul_le_mul_of_nonneg_right (hj i (Nat.le_of_not_gt hi)) (hd i)
      _ = (N : ℝ) + ε / 2 * (r j - 1)⁻¹ := by
        rw [(hfinite.add (hs.hasSum.mul_left (ε / 2))).tsum_eq, tsum_discount (hr j)]
  have hrj : 0 < r j - 1 := sub_pos.mpr (hr j)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · calc
      (r j - 1) * ∑' i, p j i * d i ≤ (r j - 1) * (N + ε / 2 * (r j - 1)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum hrj.le
      _ = (r j - 1) * N + ε / 2 := by
        rw [mul_add, mul_left_comm, mul_inv_cancel₀ hrj.ne', mul_one]
      _ < ε := by linarith
  · exact mul_nonneg hrj.le (tsum_nonneg fun i => mul_nonneg (hp j i).1 (hd i))

private theorem tendsto_sharpPeak_eigenvector_classes {κ : ℕ} (hκ : 2 ≤ κ) {σ a : ℝ}
    (hσ : 1 < σ) (ha : 0 < a) {ℓ : ℕ → ℕ} {q : ℕ → ℝ} (hℓ : Tendsto ℓ atTop atTop)
    (hq : Tendsto q atTop (𝓝 0)) (hℓq : Tendsto (fun j => (ℓ j : ℝ) * q j) atTop (𝓝 a))
    (hqm : ∀ j, 0 < q j ∧ q j < 1) (w : ∀ j, Genotype κ (ℓ j))
    {r : ℕ → ℝ} (hr : ∀ j, 1 < r j) (x : ∀ j, Genotype κ (ℓ j) → ℝ)
    (hx : ∀ j v, 0 < x j v) (hxs : ∀ j, (∑ v, x j v) = 1)
    (hrx : ∀ j, r j = 1 + (σ - 1) * x j (w j))
    (heigen : ∀ j v, ∑ u, x j u * (fitness σ (w j) u * mutationKernel κ (ℓ j) (q j) u v) =
      r j * x j v) (k : ℕ) :
    (σ * Real.exp (-a) ≤ 1 → Tendsto (fun j => ∑ v ∈ hammingClass κ (ℓ j) (w j) k, x j v)
      atTop (𝓝 0)) ∧
    (1 < σ * Real.exp (-a) → Tendsto (fun j => ∑ v ∈ hammingClass κ (ℓ j) (w j) k, x j v)
      atTop (𝓝 (quasispeciesLimit σ a k))) := by
  let p : ℕ → ℕ → ℕ → ℝ := fun j => mutationClassWeight (q j) (w j)
  let b := Real.exp (-a)
  have hb : b ∈ Set.Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.mpr ha)⟩
  have hp (j i k : ℕ) : p j i k ∈ Set.Icc 0 1 := mutationClassWeight_mem hκ (hqm j) _ _ _
  have hgeom (j k : ℕ) : (∑ v ∈ hammingClass κ (ℓ j) (w j) k, x j v) =
      (r j - 1) * ∑' i, p j i k * (r j)⁻¹ ^ (i + 1) :=
    eigenvector_eq_discounted_kernel hκ (hqm j) (hr j) (w j) (x j)
      (fun v => (hx j v).le) (hxs j) (hrx j) (heigen j) _
  have hzero (j : ℕ) : hammingClass κ (ℓ j) (w j) 0 = {w j} := by
    ext v
    simp [hammingClass]
  have hdiag (j : ℕ) : σ * p j 0 0 ≤ r j := by
    have hle := Finset.single_le_sum (f := fun u =>
      x j u * (fitness σ (w j) u * mutationKernel κ (ℓ j) (q j) u (w j)))
      (fun u _ => mul_nonneg (hx j u).le (mul_nonneg
        (by unfold fitness; split_ifs <;> linarith)
        (mutationKernel_pos hκ (hqm j) _ _).le)) (Finset.mem_univ (w j))
    rw [heigen j, fitness, ite_eq_left rfl] at hle
    have h00 : p j 0 0 = mutationKernel κ (ℓ j) (q j) (w j) (w j) := by
      simp [p, mutationClassWeight, hzero, mutationAfter]
    rw [h00]
    apply le_of_mul_le_mul_left _ (hx j (w j))
    simpa only [mul_comm (x j (w j))] using hle
  have hreturn (j : ℕ) : (∑' i, p j i 0 * (r j)⁻¹ ^ (i + 1)) = (σ - 1)⁻¹ := by
    have h := hgeom j 0
    have hminus : r j - 1 = (σ - 1) * x j (w j) := by linarith [hrx j]
    rw [hzero, Finset.sum_singleton, hminus] at h
    rw [← one_div (σ - 1)]
    apply (eq_div_iff (sub_ne_zero.mpr hσ.ne')).2
    apply mul_left_cancel₀ (hx j (w j)).ne'
    linear_combination -h
  have hpow (i : ℕ) : Real.exp (-((i + 1 : ℕ) : ℝ) * a) = b ^ (i + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hK (i k : ℕ) : Tendsto (fun j => p j i k) atTop
      (𝓝 (b ^ (i + 1) * (((i + 1 : ℕ) : ℝ) * a) ^ k / k.factorial)) := by
    rw [← hpow]
    exact tendsto_mutationClassWeight hκ ha.le hℓ hq hℓq hqm w i k
  have hK0 (i : ℕ) : Tendsto (fun j => p j i 0) atTop (𝓝 (b ^ (i + 1))) := by
    simpa using hK i 0
  have hR := tendsto_perron_root hσ hb hr (fun j i => hp j i 0) hdiag hK0 hreturn
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [max_eq_left h] at hR
    exact (tendsto_discounted_class_at_one hr hR (fun j i => hp j i k)
      (fun _ hε => eventually_mutationClassWeight_le hκ ha hq hℓq hqm w k hε)).congr
      (fun j => (hgeom j k).symm)
  · rw [max_eq_right h.le] at hR
    let s := (1 + σ * b) / 2
    have hs : 1 < s := by dsimp [s]; linarith
    have hs' : s < σ * b := by dsimp [s]; linarith
    have hinv : Tendsto (fun j => (r j)⁻¹) atTop (𝓝 ((σ * b)⁻¹)) :=
      hR.inv₀ (by positivity)
    have hterm (i : ℕ) :
        b ^ (i + 1) * (((i + 1 : ℕ) : ℝ) * a) ^ k / k.factorial *
            (σ * b)⁻¹ ^ (i + 1) =
          (a ^ k / k.factorial) * (((i + 1 : ℕ) : ℝ) ^ k / σ ^ (i + 1)) := by
      have hb' : b ≠ 0 := hb.1.ne'
      have hσ' : σ ≠ 0 := (zero_lt_one.trans hσ).ne'
      have hk' : (k.factorial : ℝ) ≠ 0 := by positivity
      simp only [mul_pow, mul_inv_rev, div_eq_mul_inv, inv_pow]
      field_simp
    have hT := tendsto_tsum_of_dominated_convergence (summable_discount hs)
      (f := fun j i => p j i k * (r j)⁻¹ ^ (i + 1))
      (fun i => (hK i k).mul (hinv.pow (i + 1))) (by
        filter_upwards [(tendsto_order.1 hR).1 s hs'] with j hj i
        have hpow' : 0 ≤ (r j)⁻¹ ^ (i + 1) :=
          pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans (hr j)).le) _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp j i k).1 hpow')]
        exact (mul_le_of_le_one_left hpow' (hp j i k).2).trans
          (pow_le_pow_left₀ (inv_nonneg.mpr (zero_lt_one.trans (hr j)).le)
            (inv_anti₀ (zero_lt_one.trans hs) hj.le) _))
    simp only [hterm, tsum_mul_left] at hT
    have hsum : Summable (fun i : ℕ => (i : ℝ) ^ k / σ ^ i) := by
      have hσ' : ‖σ⁻¹‖ < 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_lt_one.trans hσ).le)]
        exact inv_lt_one_of_one_lt₀ hσ
      simpa only [inv_pow, ← div_eq_mul_inv] using summable_pow_mul_geometric_of_norm_lt_one k hσ'
    have hf : Summable (fun i : ℕ => if 1 ≤ i then (i : ℝ) ^ k / σ ^ i else 0) := by
      refine hsum.congr_cofinite ?_
      filter_upwards [Filter.eventually_cofinite_ne (0 : ℕ)] with i hi
      rw [ite_eq_left (Nat.one_le_iff_ne_zero.2 hi)]
    have hseries :
        (∑' i : ℕ, if 1 ≤ i then (i : ℝ) ^ k / σ ^ i else 0) =
          ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ k / σ ^ (i + 1) := by
      rw [hf.tsum_eq_zero_add]
      simp only [show ¬1 ≤ (0 : ℕ) by omega, ite_false, zero_add]
      congr 1
    rw [quasispeciesLimit, hseries]
    have hlim := (hR.sub_const 1).mul hT
    rw [← mul_assoc] at hlim
    exact hlim.congr (fun j => (hgeom j k).symm)

/-! ### Measurability and independence of the generations -/

private theorem measurable_sum_range {α M : Type*} [MeasurableSpace α] [AddCommMonoid M]
    [MeasurableSpace M] [MeasurableAdd₂ M] {N : α → ℕ} (hN : Measurable N) {f : ℕ → α → M}
    (hf : ∀ i, Measurable (f i)) :
    Measurable (fun a => ∑ i ∈ Finset.range (N a), f i a) := by
  have h : Measurable (fun p : ℕ × α => ∑ i ∈ Finset.range p.1, f i p.2) :=
    measurable_from_prod_countable_right fun n =>
      Finset.measurable_fun_sum (Finset.range n) fun i _ => hf i
  exact h.comp (hN.prodMk measurable_id)

private theorem aemeasurable_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℕ} (hN : AEMeasurable N P) {f : ℕ → Ω → ℕ}
    (hf : ∀ i, AEMeasurable (f i) P) :
    AEMeasurable (fun ω => ∑ i ∈ Finset.range (N ω), f i ω) P := by
  have h := measurable_sum_range hN.measurable_mk (fun i => (hf i).measurable_mk)
  have he : ∀ᵐ ω ∂P, ∀ i, f i ω = (hf i).mk (f i) ω :=
    ae_all_iff.2 fun i => (hf i).ae_eq_mk
  refine h.aemeasurable.congr ?_
  filter_upwards [hN.ae_eq_mk, he] with ω hω hfω
  simp only [← hω, ← hfω]

private abbrev OffspringIndex (G : Type*) := (ℕ × G × ℕ) ⊕ (ℕ × G × ℕ × ℕ)

private def offspringIndexGeneration {G : Type*} : OffspringIndex G → ℕ
  | .inl (n, _, _) => n
  | .inr (n, _, _, _) => n

/-- All offspring counts and mutant types, as one family indexed by `OffspringIndex`. -/
private def offVar {Ω G : Type*} (ξ : ℕ → G → ℕ → Ω → ℕ) (μ : ℕ → G → ℕ → ℕ → Ω → G) :
    OffspringIndex G → Ω → ℕ ⊕ G := fun i ω =>
  match i with
  | .inl (n, u, j) => Sum.inl (ξ n u j ω)
  | .inr (n, u, j, c) => Sum.inr (μ n u j c ω)

private def populationFromHistory {G : Type*} [Fintype G] [DecidableEq G]
    (u₀ : G) : ∀ n, ({i : OffspringIndex G // offspringIndexGeneration i < n} → ℕ ⊕ G) → G → ℕ
  | 0, _, v => if v = u₀ then 1 else 0
  | n + 1, h, v =>
    ∑ u, ∑ i ∈ Finset.range (populationFromHistory u₀ n
        (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.property⟩) u),
      ∑ c ∈ Finset.range ((h ⟨.inl (n, u, i), Nat.lt_succ_self n⟩).elim id (fun _ => 0)),
        if (h ⟨.inr (n, u, i, c), Nat.lt_succ_self n⟩).elim (fun _ => u₀) id = v then 1 else 0

private theorem measurable_populationFromHistory {G : Type*} [Fintype G] [DecidableEq G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (u₀ : G) (n : ℕ) :
    Measurable (populationFromHistory u₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    apply Measurable.of_eval
    intro v
    simp only [populationFromHistory]
    apply Finset.measurable_fun_sum
    intro u _
    have hrestrict : Measurable
        (fun h : {i : OffspringIndex G // offspringIndexGeneration i < n + 1} → ℕ ⊕ G =>
          fun j : {i : OffspringIndex G // offspringIndexGeneration i < n} =>
            h ⟨j.val, Nat.lt_succ_of_lt j.property⟩) :=
      Measurable.of_eval fun j => measurable_pi_apply
        (⟨j.val, Nat.lt_succ_of_lt j.property⟩ :
          {i : OffspringIndex G // offspringIndexGeneration i < n + 1})
    refine measurable_sum_range ((measurable_pi_apply u).comp (ih.comp hrestrict)) ?_
    intro i
    have hcount : Measurable (Sum.elim id (fun _ : G => (0 : ℕ))) :=
      measurable_id.sumElim measurable_const
    refine measurable_sum_range (hcount.comp (measurable_pi_apply _)) ?_
    intro c
    have hchild : Measurable (Sum.elim (fun _ : ℕ => u₀) id) :=
      measurable_const.sumElim measurable_id
    have hmatch : Measurable (fun g : G => if g = v then (1 : ℕ) else 0) :=
      measurable_of_finite _
    exact hmatch.comp (hchild.comp (measurable_pi_apply _))

/-- The populations of generations `0, …, m`, read off the offspring history before `m`. -/
private def trajFromHistory {G : Type*} [Fintype G] [DecidableEq G] (u₀ : G) (m : ℕ)
    (h : {i : OffspringIndex G // offspringIndexGeneration i < m} → ℕ ⊕ G) :
    Fin (m + 1) → G → ℕ := fun k =>
  populationFromHistory u₀ k
    (fun i => h ⟨i.val, lt_of_lt_of_le i.property (Nat.lt_succ_iff.1 k.isLt)⟩)

private theorem measurable_trajFromHistory {G : Type*} [Fintype G] [DecidableEq G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (u₀ : G) (m : ℕ) :
    Measurable (trajFromHistory u₀ m) := by
  refine measurable_pi_iff.2 fun k => (measurable_populationFromHistory u₀ k).comp ?_
  exact measurable_pi_iff.2 fun i => measurable_pi_apply _

/-- The next generation computed from a population `z` and the offspring data of generation `m`. -/
private def stepFromGen {G : Type*} [Fintype G] [DecidableEq G] (m : ℕ) (z : G → ℕ)
    (b : {i : OffspringIndex G // offspringIndexGeneration i = m} → ℕ ⊕ G) : G → ℕ := fun v =>
  ∑ u, ∑ i ∈ Finset.range (z u),
    ∑ c ∈ Finset.range ((b ⟨.inl (m, u, i), rfl⟩).elim id (fun _ => 0)),
      if (b ⟨.inr (m, u, i, c), rfl⟩).elim (fun _ => u) id = v then 1 else 0

private theorem measurable_stepFromGen {G : Type*} [Fintype G] [DecidableEq G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (m : ℕ) (z : G → ℕ) :
    Measurable (stepFromGen m z) := by
  refine measurable_pi_iff.2 fun v => ?_
  refine Finset.measurable_fun_sum _ fun u _ => Finset.measurable_fun_sum _ fun i _ => ?_
  have hcount : Measurable (Sum.elim id (fun _ : G => (0 : ℕ))) :=
    measurable_id.sumElim measurable_const
  refine measurable_sum_range (hcount.comp (measurable_pi_apply _)) fun c => ?_
  have hchild : Measurable (Sum.elim (fun _ : ℕ => u) id) :=
    measurable_const.sumElim measurable_id
  have hmatch : Measurable (fun g : G => if g = v then (1 : ℕ) else 0) :=
    measurable_of_finite _
  exact hmatch.comp (hchild.comp (measurable_pi_apply _))

/-- The next generation of a population `z` in generation `m`, as a random vector. -/
private def nextPop {Ω G : Type*} [Fintype G] [DecidableEq G] (ξ : ℕ → G → ℕ → Ω → ℕ)
    (μ : ℕ → G → ℕ → ℕ → Ω → G) (m : ℕ) (z : G → ℕ) (ω : Ω) : G → ℕ := fun v =>
  ∑ u, ∑ i ∈ Finset.range (z u), ∑ c ∈ Finset.range (ξ m u i ω),
    if μ m u i c ω = v then 1 else 0

private theorem lintegral_comp_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → α} {V : Ω → β} (hH : AEMeasurable H P) (hV : AEMeasurable V P)
    (hind : IndepFun H V P) {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (H ω, V ω) ∂P = ∫⁻ ω, ∫⁻ ω', F (H ω, V ω') ∂P ∂P := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hH hV).1 hind
  calc ∫⁻ ω, F (H ω, V ω) ∂P = ∫⁻ p, F p ∂(P.map fun ω => (H ω, V ω)) :=
        (lintegral_map' hF.aemeasurable (hH.prodMk hV)).symm
    _ = ∫⁻ p, F p ∂((P.map H).prod (P.map V)) := by rw [hmap]
    _ = ∫⁻ a, ∫⁻ b, F (a, b) ∂(P.map V) ∂(P.map H) := lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ ω, ∫⁻ b, F (H ω, b) ∂(P.map V) ∂P :=
        lintegral_map' hF.lintegral_prod_right'.aemeasurable hH
    _ = ∫⁻ ω, ∫⁻ ω', F (H ω, V ω') ∂P ∂P := by
        congr 1
        funext ω
        exact lintegral_map' (hF.comp measurable_prodMk_left).aemeasurable hV

private theorem offVar_inl {Ω G : Type*} (ξ : ℕ → G → ℕ → Ω → ℕ) (μ : ℕ → G → ℕ → ℕ → Ω → G)
    (n : ℕ) (u : G) (j : ℕ) (ω : Ω) : offVar ξ μ (Sum.inl (n, u, j)) ω = Sum.inl (ξ n u j ω) :=
  rfl

private theorem offVar_inr {Ω G : Type*} (ξ : ℕ → G → ℕ → Ω → ℕ) (μ : ℕ → G → ℕ → ℕ → Ω → G)
    (n : ℕ) (u : G) (j c : ℕ) (ω : Ω) :
    offVar ξ μ (Sum.inr (n, u, j, c)) ω = Sum.inr (μ n u j c ω) :=
  rfl

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {κ ℓ : ℕ} {σ q : ℝ}
  {w : Genotype κ ℓ} {X : ℕ → Ω → Genotype κ ℓ → ℕ} {ξ : ℕ → Genotype κ ℓ → ℕ → Ω → ℕ}
  {μ : ℕ → Genotype κ ℓ → ℕ → ℕ → Ω → Genotype κ ℓ}

private theorem aemeasurable_offVar (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ)
    (i : OffspringIndex (Genotype κ ℓ)) : AEMeasurable (offVar ξ μ i) P := by
  rcases i with ⟨m, u, j⟩ | ⟨m, u, j, c⟩
  · exact measurable_inl.comp_aemeasurable (hmodel.2.2.1 m u j).aemeasurable
  · exact measurable_inr.comp_aemeasurable (hmodel.2.2.2.1 m u j c).aemeasurable

private theorem iIndepFun_offVar (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) :
    iIndepFun (offVar ξ μ) P :=
  (iIndepFun_congr fun j => Filter.Eventually.of_forall fun ω => by
    rcases j with ⟨n, u, j⟩ | ⟨n, u, j, c⟩ <;> rfl).1 hmodel.2.2.2.2

private theorem X_succ (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ) (ω : Ω) :
    X (m + 1) ω = nextPop ξ μ m (X m ω) ω :=
  funext fun v => hmodel.2.1 m ω v

private theorem populationFromHistory_ae (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ)
    {u₀ : Genotype κ ℓ} (hu₀ : ∀ᵐ ω ∂P, X 0 ω u₀ = 1 ∧ ∀ u, u ≠ u₀ → X 0 ω u = 0) (m : ℕ) :
    (fun ω => populationFromHistory u₀ m (fun i => offVar ξ μ i.val ω)) =ᵐ[P] X m := by
  induction m with
  | zero =>
    filter_upwards [hu₀] with ω hw
    funext v
    by_cases hv : v = u₀
    · subst v
      simpa [populationFromHistory] using hw.1.symm
    · simpa [populationFromHistory, hv] using (hw.2 v hv).symm
  | succ m ih =>
    filter_upwards [ih] with ω hw
    funext v
    simp only [populationFromHistory, offVar_inl, offVar_inr, Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [hw]
    exact (hmodel.2.1 m ω v).symm

private theorem aemeasurable_population (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ)
    (n : ℕ) : AEMeasurable (X n) P := by
  obtain ⟨u₀, hu₀⟩ := hmodel.1
  refine AEMeasurable.congr ?_ (populationFromHistory_ae hmodel hu₀ n)
  exact (measurable_populationFromHistory u₀ n).comp_aemeasurable
    (AEMeasurable.of_eval fun i => aemeasurable_offVar hmodel _)

private theorem aemeasurable_traj (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ) :
    AEMeasurable (fun ω (k : Fin (m + 1)) => X k ω) P :=
  AEMeasurable.of_eval fun k => aemeasurable_population hmodel k

private theorem nullMeasurableSet_survival (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) :
    NullMeasurableSet (survivalSet κ ℓ X) P := by
  have hset : survivalSet κ ℓ X = ⋂ n : ℕ, (fun ω => X n ω) ⁻¹' {z | 0 < totalPop κ ℓ z} := by
    ext ω
    simp [survivalSet]
  rw [hset]
  exact NullMeasurableSet.iInter fun n =>
    (aemeasurable_population hmodel n).nullMeasurableSet_preimage (Set.to_countable _).measurableSet

/-- **One-step conditioning.** Integrating a function of the trajectory up to generation `m`
times a function of `(X m, X (m+1))` amounts to integrating out the offspring of generation `m`
with the population `X m` frozen. -/
private theorem lintegral_step [IsProbabilityMeasure P]
    (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ)
    (g : (Fin (m + 1) → Genotype κ ℓ → ℕ) → ℝ≥0∞)
    (Ψ : (Genotype κ ℓ → ℕ) → (Genotype κ ℓ → ℕ) → ℝ≥0∞) :
    ∫⁻ ω, g (fun k => X k ω) * Ψ (X m ω) (X (m + 1) ω) ∂P =
      ∫⁻ ω, g (fun k => X k ω) * ∫⁻ ω', Ψ (X m ω) (nextPop ξ μ m (X m ω) ω') ∂P ∂P := by
  obtain ⟨u₀, hu₀⟩ := hmodel.1
  let H : Ω → ({i : OffspringIndex (Genotype κ ℓ) // offspringIndexGeneration i < m} →
      ℕ ⊕ Genotype κ ℓ) := fun ω i => offVar ξ μ i.val ω
  let V : Ω → ({i : OffspringIndex (Genotype κ ℓ) // offspringIndexGeneration i = m} →
      ℕ ⊕ Genotype κ ℓ) := fun ω i => offVar ξ μ i.val ω
  have hH : AEMeasurable H P := AEMeasurable.of_eval fun i => aemeasurable_offVar hmodel _
  have hV : AEMeasurable V P := AEMeasurable.of_eval fun i => aemeasurable_offVar hmodel _
  have hdis : Disjoint {i : OffspringIndex (Genotype κ ℓ) | offspringIndexGeneration i < m}
      {i : OffspringIndex (Genotype κ ℓ) | offspringIndexGeneration i = m} :=
    Set.disjoint_left.2 fun i hi hj => (ne_of_lt hi) hj
  have hind : IndepFun H V P :=
    iIndepFun.indepFun_set₀ hdis (iIndepFun_offVar hmodel) (aemeasurable_offVar hmodel)
  let T := trajFromHistory u₀ m
  have hT : Measurable T := measurable_trajFromHistory u₀ m
  have htraj : (fun ω (k : Fin (m + 1)) => X k ω) =ᵐ[P] fun ω => T (H ω) := by
    have h := ae_all_iff.2 fun k : Fin (m + 1) => populationFromHistory_ae hmodel hu₀ k
    filter_upwards [h] with ω hω
    funext k
    exact (hω k).symm
  let F : _ × _ → ℝ≥0∞ := fun p =>
    g (T p.1) * Ψ (T p.1 (Fin.last m)) (stepFromGen m (T p.1 (Fin.last m)) p.2)
  have hF : Measurable F := by
    refine ((measurable_of_countable g).comp (hT.comp measurable_fst)).mul ?_
    have hΨ : Measurable (fun p : (Genotype κ ℓ → ℕ) × _ => Ψ p.1 (stepFromGen m p.1 p.2)) :=
      measurable_from_prod_countable_right fun z =>
        (measurable_of_countable (Ψ z)).comp (measurable_stepFromGen m z)
    exact hΨ.comp (((measurable_pi_apply _).comp (hT.comp measurable_fst)).prodMk measurable_snd)
  have hL : (fun ω => g (fun k => X k ω) * Ψ (X m ω) (X (m + 1) ω)) =ᵐ[P]
      fun ω => F (H ω, V ω) := by
    filter_upwards [htraj] with ω hω
    have hm : X m ω = T (H ω) (Fin.last m) := congrFun hω (Fin.last m)
    simp only [F, ← hω, ← hm, X_succ hmodel m ω]
    rfl
  have hR : (fun ω => g (fun k => X k ω) *
      ∫⁻ ω', Ψ (X m ω) (nextPop ξ μ m (X m ω) ω') ∂P) =ᵐ[P]
      fun ω => ∫⁻ ω', F (H ω, V ω') ∂P := by
    filter_upwards [htraj] with ω hω
    have hm : X m ω = T (H ω) (Fin.last m) := congrFun hω (Fin.last m)
    simp only [F, ← hω, ← hm]
    have hmeas : AEMeasurable (fun ω' => Ψ (X m ω) (stepFromGen m (X m ω) (V ω'))) P :=
      ((measurable_of_countable (Ψ (X m ω))).comp
        (measurable_stepFromGen m (X m ω))).comp_aemeasurable hV
    rw [lintegral_const_mul'' _ hmeas]
    rfl
  rw [lintegral_congr_ae hL, lintegral_congr_ae hR]
  exact lintegral_comp_of_indepFun hH hV hind hF

end Process

/-! ### Moments of one generation step -/

/-- `∑ v, z v * c v` for a population vector `z`. -/
private noncomputable def dotN {G : Type*} [Fintype G] (z : G → ℕ) (c : G → ℝ) : ℝ :=
  ∑ v, (z v : ℝ) * c v

/-- The mean offspring operator `c ↦ (u ↦ ∑ v, A(u,v) c v)`, with `A(u,v) = σ_u M(u,v)`. -/
private noncomputable def matVec (σ : ℝ) {κ ℓ : ℕ} (w : Genotype κ ℓ) (q : ℝ)
    (c : Genotype κ ℓ → ℝ) (u : Genotype κ ℓ) : ℝ :=
  ∑ v, fitness σ w u * mutationKernel κ ℓ q u v * c v

/-- The total weight `∑ c (type)` over the children of the `i`-th `u` individual of generation
`m`. -/
private noncomputable def compTerm {Ω G : Type*} (ξ : ℕ → G → ℕ → Ω → ℕ)
    (μ : ℕ → G → ℕ → ℕ → Ω → G) (m : ℕ) (u : G) (i : ℕ) (c : G → ℝ) (ω : Ω) : ℝ :=
  ∑ c' ∈ Finset.range (ξ m u i ω), c (μ m u i c' ω)

private theorem dotN_nonneg {G : Type*} [Fintype G] (z : G → ℕ) {c : G → ℝ}
    (hc : ∀ v, 0 ≤ c v) : 0 ≤ dotN z c :=
  Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (hc v)

private theorem dotN_nextPop {Ω G : Type*} [Fintype G] [DecidableEq G]
    (ξ : ℕ → G → ℕ → Ω → ℕ) (μ : ℕ → G → ℕ → ℕ → Ω → G) (m : ℕ) (z : G → ℕ) (c : G → ℝ)
    (ω : Ω) :
    dotN (nextPop ξ μ m z ω) c =
      ∑ p ∈ Finset.univ.sigma fun u => Finset.range (z u), compTerm ξ μ m p.1 p.2 c ω := by
  simp only [dotN, nextPop, compTerm, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_sigma, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  simp [Finset.sum_ite_eq]

private theorem mutationMeasure_singleton (κ ℓ : ℕ) (q : ℝ) (u v : Genotype κ ℓ) :
    mutationMeasure κ ℓ q u {v} = ENNReal.ofReal (mutationKernel κ ℓ q u v) := by
  simp [mutationMeasure, Measure.dirac_apply', Set.indicator_apply]

private theorem mutationKernel_le_one {κ ℓ : ℕ} (hκ : 2 ≤ κ) {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    (u v : Genotype κ ℓ) : mutationKernel κ ℓ q u v ≤ 1 := by
  rw [← sum_mutationKernel hκ q u]
  exact Finset.single_le_sum (fun v _ => mutationKernel_nonneg hκ hq u v) (Finset.mem_univ v)

private theorem fitness_nonneg {σ : ℝ} (hσ : 1 < σ) {κ ℓ : ℕ} (w u : Genotype κ ℓ) :
    0 ≤ fitness σ w u := by
  unfold fitness
  split_ifs <;> linarith

private theorem fitness_le {σ : ℝ} (hσ : 1 < σ) {κ ℓ : ℕ} (w u : Genotype κ ℓ) :
    fitness σ w u ≤ σ := by
  unfold fitness
  split_ifs <;> linarith

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {κ ℓ : ℕ} {σ q : ℝ}
  {w : Genotype κ ℓ} {X : ℕ → Ω → Genotype κ ℓ → ℕ} {ξ : ℕ → Genotype κ ℓ → ℕ → Ω → ℕ}
  {μ : ℕ → Genotype κ ℓ → ℕ → ℕ → Ω → Genotype κ ℓ}

private theorem integral_comp_mutant [IsProbabilityMeasure P] (hκ : 2 ≤ κ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ)
    (u : Genotype κ ℓ) (i c : ℕ) (f : Genotype κ ℓ → ℝ) :
    ∫ ω, f (μ m u i c ω) ∂P = ∑ v, mutationKernel κ ℓ q u v * f v := by
  have h := hmodel.2.2.2.1 m u i c
  rw [← integral_map h.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [smul_eq_mul, measureReal_def, h.map_eq, mutationMeasure_singleton,
    ENNReal.toReal_ofReal (mutationKernel_nonneg hκ ⟨hq.1.le, hq.2.le⟩ u v)]

private theorem compTerm_moments [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ)
    (u : Genotype κ ℓ) (i : ℕ) (c : Genotype κ ℓ → ℝ) :
    MemLp (compTerm ξ μ m u i c) 2 P ∧ P[compTerm ξ μ m u i c] = matVec σ w q c u ∧
      variance (compTerm ξ μ m u i c) P ≤ σ * ∑ v, c v ^ 2 := by
  let N := ξ m u i
  let Y : ℕ → Ω → ℝ := fun c' ω => c (μ m u i c' ω)
  have hfit := fitness_nonneg hσ w u
  have hlawN := hmodel.2.2.1 m u i
  have hcast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_from_nat
  have hN₂ : MemLp (fun ω => (N ω : ℝ)) 2 P :=
    hlawN.memLp_comp (f := fun n : ℕ => (n : ℝ))
      ((memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_natCast_sq_poissonMeasure _))
  have hcb (g : Genotype κ ℓ) : ‖c g‖ ≤ ∑ v, |c v| := by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun v => |c v|) (fun v _ => abs_nonneg _)
      (Finset.mem_univ g)
  have hY₂ : MemLp (Y 0) 2 P :=
    MemLp.of_bound ((measurable_of_finite c).comp_aemeasurable
      (hmodel.2.2.2.1 m u i 0).aemeasurable).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun ω => hcb _)
  have hYiid : iIndepFun Y P := by
    have h1 := (iIndepFun_offVar hmodel).precomp
      (g := fun c' : ℕ => (Sum.inr (m, u, i, c') : OffspringIndex (Genotype κ ℓ)))
      (fun a b h => by simpa using h)
    exact h1.comp (fun _ => Sum.elim (fun _ : ℕ => (0 : ℝ)) c)
      (fun _ => measurable_const.sumElim (measurable_of_finite c))
  have hYid (c' : ℕ) : IdentDistrib (Y c') (Y 0) P P :=
    ((hmodel.2.2.2.1 m u i c').identDistrib (hmodel.2.2.2.1 m u i 0)).comp
      (measurable_of_finite c)
  have hNY : IndepFun N (fun ω c' => Y c' ω) P := by
    have hdis : Disjoint ({Sum.inl (m, u, i)} : Set (OffspringIndex (Genotype κ ℓ)))
        (Set.range fun c' : ℕ => (Sum.inr (m, u, i, c') : OffspringIndex (Genotype κ ℓ))) := by
      refine Set.disjoint_left.2 ?_
      rintro _ rfl ⟨c', hc'⟩
      cases hc'
    have h := iIndepFun.indepFun_set₀ hdis (iIndepFun_offVar hmodel) (aemeasurable_offVar hmodel)
    have hφ : Measurable (fun b : ({Sum.inl (m, u, i)} : Set (OffspringIndex (Genotype κ ℓ))) →
        ℕ ⊕ Genotype κ ℓ => (b ⟨Sum.inl (m, u, i), Set.mem_singleton _⟩).elim id (fun _ => 0)) :=
      (measurable_id.sumElim measurable_const).comp (measurable_pi_apply _)
    have hψ : Measurable (fun (b : (Set.range fun c' : ℕ =>
        (Sum.inr (m, u, i, c') : OffspringIndex (Genotype κ ℓ))) → ℕ ⊕ Genotype κ ℓ) (c' : ℕ) =>
        (b ⟨Sum.inr (m, u, i, c'), c', rfl⟩).elim (fun _ => (0 : ℝ)) c) :=
      measurable_pi_iff.2 fun c' =>
        (measurable_const.sumElim (measurable_of_finite c)).comp (measurable_pi_apply _)
    exact h.comp hφ hψ
  obtain ⟨hmem, hmean, hvar⟩ :=
    MathlibExt.Probability.compoundSum_moments hlawN.aemeasurable hN₂ hY₂ hYiid hYid hNY
  have hEN : P[fun ω => (N ω : ℝ)] = fitness σ w u := by
    change P[(fun n : ℕ => (n : ℝ)) ∘ N] = _
    rw [hlawN.integral_comp hcast.aestronglyMeasurable, integral_natCast_poissonMeasure,
      Real.coe_toNNReal _ hfit]
  have hVN : Var[fun ω => (N ω : ℝ); P] = fitness σ w u := by
    change Var[(fun n : ℕ => (n : ℝ)) ∘ N; P] = _
    rw [← variance_map hcast.aemeasurable hlawN.aemeasurable, hlawN.map_eq,
      variance_natCast_poissonMeasure, Real.coe_toNNReal _ hfit]
  have hEY : P[Y 0] = ∑ v, mutationKernel κ ℓ q u v * c v :=
    integral_comp_mutant hκ hq hmodel m u i 0 c
  have hEY2 : P[Y 0 ^ 2] = ∑ v, mutationKernel κ ℓ q u v * c v ^ 2 :=
    integral_comp_mutant hκ hq hmodel m u i 0 (fun v => c v ^ 2)
  have hVY : Var[Y 0; P] = P[Y 0 ^ 2] - P[Y 0] ^ 2 := variance_eq_sub hY₂
  refine ⟨hmem, ?_, ?_⟩
  · change P[fun ω => ∑ c' ∈ Finset.range (N ω), Y c' ω] = _
    rw [hmean, hEN, hEY, matVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  · change Var[fun ω => ∑ c' ∈ Finset.range (N ω), Y c' ω; P] ≤ _
    rw [hvar, hEN, hVN, hVY, hEY2]
    have hle : ∑ v, mutationKernel κ ℓ q u v * c v ^ 2 ≤ ∑ v, c v ^ 2 :=
      Finset.sum_le_sum fun v _ => mul_le_of_le_one_left (sq_nonneg _)
        (mutationKernel_le_one hκ ⟨hq.1.le, hq.2.le⟩ u v)
    have hnn : 0 ≤ ∑ v, mutationKernel κ ℓ q u v * c v ^ 2 :=
      Finset.sum_nonneg fun v _ =>
        mul_nonneg (mutationKernel_nonneg hκ ⟨hq.1.le, hq.2.le⟩ u v) (sq_nonneg _)
    calc fitness σ w u * (∑ v, mutationKernel κ ℓ q u v * c v ^ 2 - P[Y 0] ^ 2) +
          fitness σ w u * P[Y 0] ^ 2 = fitness σ w u * ∑ v, mutationKernel κ ℓ q u v * c v ^ 2 :=
          by ring
      _ ≤ σ * ∑ v, c v ^ 2 :=
          mul_le_mul (fitness_le hσ w u) hle hnn (zero_le_one.trans hσ.le)

/-- The children's weight of one parent, as a function of the parent's offspring block. -/
private def blockSet {G : Type*} (m : ℕ) (u : G) (i : ℕ) : Set (OffspringIndex G) :=
  {j | j = Sum.inl (m, u, i) ∨ ∃ c, j = Sum.inr (m, u, i, c)}

private noncomputable def blockTerm {G : Type*} (m : ℕ) (u : G) (i : ℕ) (c : G → ℝ)
    (b : blockSet m u i → ℕ ⊕ G) : ℝ :=
  ∑ c' ∈ Finset.range ((b ⟨Sum.inl (m, u, i), Or.inl rfl⟩).elim id (fun _ => 0)),
    (b ⟨Sum.inr (m, u, i, c'), Or.inr ⟨c', rfl⟩⟩).elim (fun _ => 0) c

private theorem measurable_blockTerm {G : Type*} [MeasurableSpace G] [Finite G]
    [MeasurableSingletonClass G] (m : ℕ) (u : G) (i : ℕ) (c : G → ℝ) :
    Measurable (blockTerm m u i c) := by
  refine measurable_sum_range
    ((measurable_id.sumElim measurable_const).comp (measurable_pi_apply _)) fun c' => ?_
  exact (measurable_const.sumElim (measurable_of_finite c)).comp (measurable_pi_apply _)

private theorem indepFun_compTerm (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ)
    {u u' : Genotype κ ℓ} {i i' : ℕ} (hne : (u, i) ≠ (u', i')) (c : Genotype κ ℓ → ℝ) :
    IndepFun (compTerm ξ μ m u i c) (compTerm ξ μ m u' i' c) P := by
  have hdis : Disjoint (blockSet m u i) (blockSet m u' i') := by
    refine Set.disjoint_left.2 ?_
    rintro x (rfl | ⟨a, rfl⟩) (h | ⟨b, h⟩) <;> simp_all
  have h := iIndepFun.indepFun_set₀ hdis (iIndepFun_offVar hmodel) (aemeasurable_offVar hmodel)
  exact h.comp (measurable_blockTerm m u i c) (measurable_blockTerm m u' i' c)

private theorem nextPop_moments [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ)
    (z : Genotype κ ℓ → ℕ) (c : Genotype κ ℓ → ℝ) :
    MemLp (fun ω => dotN (nextPop ξ μ m z ω) c) 2 P ∧
      P[fun ω => dotN (nextPop ξ μ m z ω) c] = dotN z (matVec σ w q c) ∧
      variance (fun ω => dotN (nextPop ξ μ m z ω) c) P ≤
        σ * (∑ v, c v ^ 2) * totalPop κ ℓ z := by
  set s := Finset.univ.sigma fun u => Finset.range (z u)
  have hfun : (fun ω => dotN (nextPop ξ μ m z ω) c) =
      fun ω => ∑ p ∈ s, compTerm ξ μ m p.1 p.2 c ω := by
    funext ω
    rw [dotN_nextPop]
  rw [hfun]
  have hmom (p : (_ : Genotype κ ℓ) × ℕ) := compTerm_moments hκ hσ hq hmodel m p.1 p.2 c
  refine ⟨memLp_finsetSum s fun p _ => (hmom p).1, ?_, ?_⟩
  · rw [integral_finsetSum s fun p _ => (hmom p).1.integrable one_le_two,
      Finset.sum_congr rfl fun p _ => (hmom p).2.1, Finset.sum_sigma]
    simp [dotN, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rw [← Finset.sum_fn, IndepFun.variance_sum (fun p _ => (hmom p).1)]
    · calc ∑ p ∈ s, variance (compTerm ξ μ m p.1 p.2 c) P ≤ ∑ _p ∈ s, σ * ∑ v, c v ^ 2 :=
            Finset.sum_le_sum fun p _ => (hmom p).2.2
        _ = σ * (∑ v, c v ^ 2) * totalPop κ ℓ z := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sigma]
            simp [totalPop, mul_comm]
    · intro p _ p' _ hne
      refine indepFun_compTerm hmodel m (fun h => hne ?_) c
      obtain ⟨a, b⟩ := p
      obtain ⟨a', b'⟩ := p'
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

private theorem lintegral_dotN_nextPop [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ)
    (z : Genotype κ ℓ → ℕ) {c : Genotype κ ℓ → ℝ} (hc : ∀ v, 0 ≤ c v) :
    ∫⁻ ω, ENNReal.ofReal (dotN (nextPop ξ μ m z ω) c) ∂P =
      ENNReal.ofReal (dotN z (matVec σ w q c)) := by
  obtain ⟨hmem, hmean, -⟩ := nextPop_moments hκ hσ hq hmodel m z c
  rw [← hmean, ofReal_integral_eq_lintegral_ofReal (hmem.integrable one_le_two)
    (ae_of_all _ fun ω => dotN_nonneg _ hc)]

private theorem lintegral_sq_nextPop [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ)
    (z : Genotype κ ℓ → ℕ) (c : Genotype κ ℓ → ℝ) :
    ∫⁻ ω, ENNReal.ofReal ((dotN (nextPop ξ μ m z ω) c - dotN z (matVec σ w q c)) ^ 2) ∂P ≤
      ENNReal.ofReal (σ * (∑ v, c v ^ 2) * totalPop κ ℓ z) := by
  obtain ⟨hmem, hmean, hvar⟩ := nextPop_moments hκ hσ hq hmodel m z c
  rw [← hmean]
  calc _ = evariance (fun ω => dotN (nextPop ξ μ m z ω) c) P :=
        (evariance_eq_lintegral_ofReal _ _).symm
    _ = ENNReal.ofReal (variance (fun ω => dotN (nextPop ξ μ m z ω) c) P) :=
        hmem.ofReal_variance_eq.symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hvar

private theorem aemeasurable_nextPop (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ)
    (z : Genotype κ ℓ → ℕ) : AEMeasurable (nextPop ξ μ m z) P := by
  have h : nextPop ξ μ m z = fun ω => stepFromGen m z (fun i => offVar ξ μ i.val ω) := by
    funext ω v
    simp only [nextPop, stepFromGen, offVar, Sum.elim_inl, Sum.elim_inr, id_eq]
    rfl
  rw [h]
  exact (measurable_stepFromGen m z).comp_aemeasurable
    (AEMeasurable.of_eval fun i : {i : OffspringIndex (Genotype κ ℓ) //
      offspringIndexGeneration i = m} => aemeasurable_offVar hmodel i.val)

private theorem lintegral_nextPop_eq_zero [IsProbabilityMeasure P] (hσ : 1 < σ)
    (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ) (z : Genotype κ ℓ → ℕ) :
    ENNReal.ofReal (Real.exp (-σ) ^ totalPop κ ℓ z) ≤
      ∫⁻ ω, ({0} : Set (Genotype κ ℓ → ℕ)).indicator 1 (nextPop ξ μ m z ω) ∂P := by
  set s := Finset.univ.sigma fun u => Finset.range (z u)
  let E : Set Ω := ⋂ p ∈ s, ξ m p.1 p.2 ⁻¹' {0}
  have hE (ω : Ω) (hω : ω ∈ E) : nextPop ξ μ m z ω = 0 := by
    funext v
    simp only [E, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp only [nextPop, Pi.zero_apply]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun i hi => ?_
    rw [hω ⟨u, i⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, hi⟩)]
    simp
  have hind : iIndepFun (fun p : (_ : Genotype κ ℓ) × ℕ => ξ m p.1 p.2) P := by
    have h1 := (iIndepFun_offVar hmodel).precomp
      (g := fun p : (_ : Genotype κ ℓ) × ℕ => (Sum.inl (m, p.1, p.2) : OffspringIndex _))
      (fun a b h => by
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    exact h1.comp (fun _ => Sum.elim id (fun _ => 0))
      (fun _ => measurable_id.sumElim measurable_const)
  have hPE : P E = ∏ p ∈ s, P (ξ m p.1 p.2 ⁻¹' {0}) :=
    hind.meas_biInter fun p _ => ⟨{0}, measurableSet_singleton 0, rfl⟩
  have hP0 (p : (_ : Genotype κ ℓ) × ℕ) :
      P (ξ m p.1 p.2 ⁻¹' {0}) = ENNReal.ofReal (Real.exp (-fitness σ w p.1)) := by
    have h := hmodel.2.2.1 m p.1 p.2
    rw [← Measure.map_apply_of_aemeasurable h.aemeasurable (measurableSet_singleton 0), h.map_eq,
      poissonMeasure_singleton]
    simp [Real.coe_toNNReal _ (fitness_nonneg hσ w p.1)]
  have hmeas : AEMeasurable (fun ω => ({0} : Set (Genotype κ ℓ → ℕ)).indicator 1
      (nextPop ξ μ m z ω)) P :=
    (measurable_of_countable (fun z' : Genotype κ ℓ → ℕ =>
      ({0} : Set (Genotype κ ℓ → ℕ)).indicator (1 : (Genotype κ ℓ → ℕ) → ℝ≥0∞)
        z')).comp_aemeasurable
      (aemeasurable_nextPop hmodel m z)
  calc ENNReal.ofReal (Real.exp (-σ) ^ totalPop κ ℓ z) =
        ∏ _p ∈ s, ENNReal.ofReal (Real.exp (-σ)) := by
        rw [Finset.prod_const, Finset.card_sigma, ← ENNReal.ofReal_pow (Real.exp_pos _).le]
        simp [totalPop]
    _ ≤ ∏ p ∈ s, P (ξ m p.1 p.2 ⁻¹' {0}) := Finset.prod_le_prod fun p _ => by
        rw [hP0]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (fitness_le hσ w p.1)))
    _ = P E := hPE.symm
    _ ≤ P {ω | (1 : ℝ≥0∞) ≤ ({0} : Set (Genotype κ ℓ → ℕ)).indicator
          (1 : (Genotype κ ℓ → ℕ) → ℝ≥0∞) (nextPop ξ μ m z ω)} :=
        measure_mono fun ω hω => by simp [hE ω hω]
    _ ≤ _ := by simpa using mul_meas_ge_le_lintegral₀ hmeas 1

end Process

/-! ### Means, variances and the martingale increments -/

/-- Perron data of the mean matrix `A(u,v) = σ_u M(u,v)`: the Perron root `r > 1`, a positive
left eigenvector `x` summing to `1`, and a positive right eigenvector `y` bounded below by
`ymin > 0`. -/
private structure PerronData (σ : ℝ) {κ ℓ : ℕ} (w : Genotype κ ℓ) (q : ℝ) where
  r : ℝ
  x : Genotype κ ℓ → ℝ
  y : Genotype κ ℓ → ℝ
  ymin : ℝ
  one_lt : 1 < r
  x_pos : ∀ u, 0 < x u
  ymin_pos : 0 < ymin
  ymin_le : ∀ u, ymin ≤ y u
  x_sum : ∑ u, x u = 1
  left : ∀ v, ∑ u, x u * (fitness σ w u * mutationKernel κ ℓ q u v) = r * x v
  right : ∀ u, matVec σ w q y u = r * y u

private theorem PerronData.y_pos {σ q : ℝ} {κ ℓ : ℕ} {w : Genotype κ ℓ}
    (E : PerronData σ w q) (u : Genotype κ ℓ) : 0 < E.y u :=
  E.ymin_pos.trans_le (E.ymin_le u)

private theorem PerronData.r_pos {σ q : ℝ} {κ ℓ : ℕ} {w : Genotype κ ℓ}
    (E : PerronData σ w q) : 0 < E.r :=
  zero_lt_one.trans E.one_lt

private theorem dotN_matVec_y {σ q : ℝ} {κ ℓ : ℕ} {w : Genotype κ ℓ} (E : PerronData σ w q)
    (z : Genotype κ ℓ → ℕ) : dotN z (matVec σ w q E.y) = E.r * dotN z E.y := by
  simp only [dotN, E.right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

private theorem totalPop_le_dotN {σ q : ℝ} {κ ℓ : ℕ} {w : Genotype κ ℓ} (E : PerronData σ w q)
    (z : Genotype κ ℓ → ℕ) : E.ymin * totalPop κ ℓ z ≤ dotN z E.y := by
  rw [totalPop, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (E.ymin_le v) (Nat.cast_nonneg _)

private theorem totalPop_eq_zero {κ ℓ : ℕ} {z : Genotype κ ℓ → ℕ}
    (h : totalPop κ ℓ z = 0) (u : Genotype κ ℓ) : z u = 0 :=
  Finset.sum_eq_zero_iff.1 h u (Finset.mem_univ u)

/-- The normalized increment `(⟨X (m+1), c⟩ - ⟨X m, A c⟩) / r^(m+1)`. -/
private noncomputable def incrN {Ω : Type*} (σ : ℝ) {κ ℓ : ℕ} (w : Genotype κ ℓ) (q : ℝ)
    (X : ℕ → Ω → Genotype κ ℓ → ℕ) (r : ℝ) (c : Genotype κ ℓ → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (dotN (X (m + 1) ω) c - dotN (X m ω) (matVec σ w q c)) / r ^ (m + 1)

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {κ ℓ : ℕ} {σ q : ℝ}
  {w : Genotype κ ℓ} {X : ℕ → Ω → Genotype κ ℓ → ℕ} {ξ : ℕ → Genotype κ ℓ → ℕ → Ω → ℕ}
  {μ : ℕ → Genotype κ ℓ → ℕ → ℕ → Ω → Genotype κ ℓ}

private theorem aemeasurable_of_traj (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ)
    {β : Type*} [MeasurableSpace β] (F : (Fin (m + 1) → Genotype κ ℓ → ℕ) → β) :
    AEMeasurable (fun ω => F (fun k => X k ω)) P :=
  (measurable_of_countable F).comp_aemeasurable (aemeasurable_traj hmodel m)

private theorem totalPop_succ_eq_zero (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ)
    {n : ℕ} {ω : Ω} (h : totalPop κ ℓ (X n ω) = 0) (k : ℕ) :
    totalPop κ ℓ (X (n + k) ω) = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← add_assoc]
    simp only [totalPop, hmodel.2.1, totalPop_eq_zero ih, Finset.range_zero, Finset.sum_empty,
      Finset.sum_const_zero]

private theorem lintegral_dotN_step [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ)
    (g : (Fin (m + 1) → Genotype κ ℓ → ℕ) → ℝ≥0∞) {c : Genotype κ ℓ → ℝ}
    (hc : ∀ v, 0 ≤ c v) :
    ∫⁻ ω, g (fun k => X k ω) * ENNReal.ofReal (dotN (X (m + 1) ω) c) ∂P =
      ∫⁻ ω, g (fun k => X k ω) * ENNReal.ofReal (dotN (X m ω) (matVec σ w q c)) ∂P := by
  refine (lintegral_step hmodel m g (fun _ z' => ENNReal.ofReal (dotN z' c))).trans ?_
  refine lintegral_congr fun ω => ?_
  rw [lintegral_dotN_nextPop hκ hσ hq hmodel m _ hc]

private theorem lintegral_dotN_iter [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ)
    (E : PerronData σ w q) (n : ℕ) (g : (Fin (n + 1) → Genotype κ ℓ → ℕ) → ℝ≥0∞) (k : ℕ) :
    ∫⁻ ω, g (fun j => X j ω) * ENNReal.ofReal (dotN (X (n + k) ω) E.y) ∂P =
      ENNReal.ofReal (E.r ^ k) *
        ∫⁻ ω, g (fun j => X j ω) * ENNReal.ofReal (dotN (X n ω) E.y) ∂P := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := lintegral_dotN_step hκ hσ hq hmodel (n + k)
      (fun t => g (fun j => t (Fin.castLE (by omega : n + 1 ≤ n + k + 1) j)))
      (fun v => (E.y_pos v).le)
    have hr0 : 0 ≤ E.r := E.r_pos.le
    calc ∫⁻ ω, g (fun j => X j ω) * ENNReal.ofReal (dotN (X (n + (k + 1)) ω) E.y) ∂P
        = ∫⁻ ω, g (fun j => X j ω) *
            ENNReal.ofReal (dotN (X (n + k) ω) (matVec σ w q E.y)) ∂P := hstep
      _ = ∫⁻ ω, ENNReal.ofReal E.r *
            (g (fun j => X j ω) * ENNReal.ofReal (dotN (X (n + k) ω) E.y)) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [dotN_matVec_y, ENNReal.ofReal_mul hr0, mul_left_comm]
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ih, ← mul_assoc,
            ← ENNReal.ofReal_mul hr0, pow_succ']

private theorem lintegral_sq_step [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ)
    (g : (Fin (m + 1) → Genotype κ ℓ → ℕ) → ℝ≥0∞) (c : Genotype κ ℓ → ℝ) :
    ∫⁻ ω, g (fun k => X k ω) * ENNReal.ofReal
        ((dotN (X (m + 1) ω) c - dotN (X m ω) (matVec σ w q c)) ^ 2) ∂P ≤
      ∫⁻ ω, g (fun k => X k ω) *
        ENNReal.ofReal (σ * (∑ v, c v ^ 2) * totalPop κ ℓ (X m ω)) ∂P := by
  refine (lintegral_step hmodel m g (fun z z' =>
    ENNReal.ofReal ((dotN z' c - dotN z (matVec σ w q c)) ^ 2))).trans_le ?_
  refine lintegral_mono fun ω => ?_
  beta_reduce
  exact mul_le_mul_right (lintegral_sq_nextPop hκ hσ hq hmodel m _ c) _

private theorem lintegral_extinct_step [IsProbabilityMeasure P] (hσ : 1 < σ)
    (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (m : ℕ)
    (g : (Fin (m + 1) → Genotype κ ℓ → ℕ) → ℝ≥0∞) :
    ∫⁻ ω, g (fun k => X k ω) * ENNReal.ofReal (Real.exp (-σ) ^ totalPop κ ℓ (X m ω)) ∂P ≤
      ∫⁻ ω, g (fun k => X k ω) *
        ({0} : Set (Genotype κ ℓ → ℕ)).indicator 1 (X (m + 1) ω) ∂P := by
  refine le_of_le_of_eq ?_ (lintegral_step hmodel m g (fun _ z' =>
    ({0} : Set (Genotype κ ℓ → ℕ)).indicator 1 z')).symm
  refine lintegral_mono fun ω => ?_
  beta_reduce
  exact mul_le_mul_right (lintegral_nextPop_eq_zero hσ hmodel m _) _

/-- **AM–GM bound for an increment.** A first-moment bound for the increment of generation `m`
against a weight `h (X n)`, `n ≤ m`, from the conditional variance bound and the geometric
growth of `⟨X m, y⟩`. -/
private theorem lintegral_abs_step [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ)
    (E : PerronData σ w q) (n k : ℕ) (h : (Genotype κ ℓ → ℕ) → ℝ≥0∞)
    (c : Genotype κ ℓ → ℝ) {a b τ : ℝ} (hτ : 0 < τ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : ∫⁻ ω, h (X n ω) * ENNReal.ofReal (dotN (X n ω) E.y) ∂P ≤ ENNReal.ofReal a)
    (hb : ∫⁻ ω, h (X n ω) ∂P ≤ ENNReal.ofReal b) :
    ∫⁻ ω, h (X n ω) * ENNReal.ofReal
        |dotN (X (n + k + 1) ω) c - dotN (X (n + k) ω) (matVec σ w q c)| ∂P ≤
      ENNReal.ofReal (Real.sqrt E.r ^ k *
        (τ * (σ * (∑ v, c v ^ 2) / E.ymin) * a + b / τ) / 2) := by
  set ρ := Real.sqrt E.r
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 E.r_pos
  have hρr : E.r ^ k = (ρ ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt E.r_pos.le]
  set Q := σ * (∑ v, c v ^ 2) / E.ymin
  have hQ : 0 ≤ Q := div_nonneg (mul_nonneg (by linarith)
    (Finset.sum_nonneg fun v _ => sq_nonneg _)) E.ymin_pos.le
  have hρk : 0 < ρ ^ k := pow_pos hρ0 k
  set t := τ / ρ ^ k
  have ht : 0 < t := div_pos hτ hρk
  set Δ : Ω → ℝ := fun ω => dotN (X (n + k + 1) ω) c - dotN (X (n + k) ω) (matVec σ w q c)
  have hpt (ω : Ω) : ENNReal.ofReal |Δ ω| ≤
      ENNReal.ofReal (t / 2) * ENNReal.ofReal (Δ ω ^ 2) + ENNReal.ofReal (1 / (2 * t)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs (Δ ω)]
    set A := |Δ ω|
    have key : t / 2 * A ^ 2 + 1 / (2 * t) - A = (t * A - 1) ^ 2 / (2 * t) := by
      field_simp
      ring
    nlinarith [div_nonneg (sq_nonneg (t * A - 1)) (by positivity : (0 : ℝ) ≤ 2 * t)]
  have hsq : ∫⁻ ω, h (X n ω) * ENNReal.ofReal (Δ ω ^ 2) ∂P ≤
      ENNReal.ofReal (Q * E.r ^ k * a) := by
    calc ∫⁻ ω, h (X n ω) * ENNReal.ofReal (Δ ω ^ 2) ∂P
        ≤ ∫⁻ ω, h (X n ω) *
            ENNReal.ofReal (σ * (∑ v, c v ^ 2) * totalPop κ ℓ (X (n + k) ω)) ∂P :=
          lintegral_sq_step hκ hσ hq hmodel (n + k)
            (fun tr => h (tr ⟨n, by omega⟩)) c
      _ ≤ ∫⁻ ω, ENNReal.ofReal Q *
            (h (X n ω) * ENNReal.ofReal (dotN (X (n + k) ω) E.y)) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [mul_left_comm, ← ENNReal.ofReal_mul hQ]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          have h1 := totalPop_le_dotN E (X (n + k) ω)
          have h2 : σ * (∑ v, c v ^ 2) = Q * E.ymin := by
            simp only [Q]
            field_simp [E.ymin_pos.ne']
          rw [h2, mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 hQ
      _ = ENNReal.ofReal Q * (ENNReal.ofReal (E.r ^ k) *
            ∫⁻ ω, h (X n ω) * ENNReal.ofReal (dotN (X n ω) E.y) ∂P) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_dotN_iter hκ hσ hq hmodel E n (fun tr => h (tr (Fin.last n))) k
      _ ≤ ENNReal.ofReal Q * (ENNReal.ofReal (E.r ^ k) * ENNReal.ofReal a) := by gcongr
      _ = ENNReal.ofReal (Q * E.r ^ k * a) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg E.r_pos.le k), ← ENNReal.ofReal_mul hQ, mul_assoc]
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (t / 2) *
      (h (X n ω) * ENNReal.ofReal (Δ ω ^ 2))) P :=
    aemeasurable_of_traj hmodel (n + k + 1) (fun tr => ENNReal.ofReal (t / 2) *
      (h (tr ⟨n, by omega⟩) * ENNReal.ofReal ((dotN (tr (Fin.last (n + k + 1))) c -
        dotN (tr ⟨n + k, by omega⟩) (matVec σ w q c)) ^ 2)))
  calc ∫⁻ ω, h (X n ω) * ENNReal.ofReal |Δ ω| ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (t / 2) * (h (X n ω) * ENNReal.ofReal (Δ ω ^ 2)) +
          ENNReal.ofReal (1 / (2 * t)) * h (X n ω) ∂P := by
        refine lintegral_mono fun ω => ?_
        calc h (X n ω) * ENNReal.ofReal |Δ ω|
            ≤ h (X n ω) * (ENNReal.ofReal (t / 2) * ENNReal.ofReal (Δ ω ^ 2) +
              ENNReal.ofReal (1 / (2 * t))) := mul_le_mul_right (hpt ω) _
          _ = _ := by ring
    _ = ENNReal.ofReal (t / 2) * ∫⁻ ω, h (X n ω) * ENNReal.ofReal (Δ ω ^ 2) ∂P +
          ENNReal.ofReal (1 / (2 * t)) * ∫⁻ ω, h (X n ω) ∂P := by
        rw [lintegral_add_left' hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (t / 2) * ENNReal.ofReal (Q * E.r ^ k * a) +
          ENNReal.ofReal (1 / (2 * t)) * ENNReal.ofReal b := by gcongr
    _ = ENNReal.ofReal (ρ ^ k * (τ * Q * a + b / τ) / 2) := by
        have ht2 : (0 : ℝ) ≤ t / 2 := div_nonneg ht.le zero_le_two
        have ht3 : (0 : ℝ) ≤ 1 / (2 * t) := one_div_nonneg.2 (by linarith)
        rw [← ENNReal.ofReal_mul ht2, ← ENNReal.ofReal_mul ht3,
          ← ENNReal.ofReal_add (mul_nonneg ht2 (mul_nonneg (mul_nonneg hQ
            (pow_nonneg E.r_pos.le k)) ha0)) (mul_nonneg ht3 hb0)]
        congr 1
        rw [hρr]
        simp only [t]
        field_simp

private theorem lintegral_dotN_zero [IsProbabilityMeasure P]
    (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (E : PerronData σ w q) :
    ∫⁻ ω, ENNReal.ofReal (dotN (X 0 ω) E.y) ∂P ≤ ENNReal.ofReal (∑ u, E.y u) := by
  obtain ⟨u₀, hu₀⟩ := hmodel.1
  calc ∫⁻ ω, ENNReal.ofReal (dotN (X 0 ω) E.y) ∂P ≤ ∫⁻ _, ENNReal.ofReal (∑ u, E.y u) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hu₀] with ω hω
        refine ENNReal.ofReal_le_ofReal ?_
        have hX : ∀ u, (X 0 ω u : ℝ) * E.y u = if u = u₀ then E.y u₀ else 0 := by
          intro u
          by_cases hu : u = u₀
          · subst hu
            simp [hω.1]
          · simp [hω.2 u hu, hu]
        simp only [dotN, hX, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact Finset.single_le_sum (fun u _ => (E.y_pos u).le) (Finset.mem_univ u₀)
    _ = ENNReal.ofReal (∑ u, E.y u) := by simp

private theorem lintegral_abs_incrN_le [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ)
    (E : PerronData σ w q) (c : Genotype κ ℓ → ℝ) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal |incrN σ w q X E.r c m ω| ∂P ≤
      ENNReal.ofReal (((σ * (∑ v, c v ^ 2) / E.ymin) * (∑ u, E.y u) + 1) / (2 * E.r) /
        Real.sqrt E.r ^ m) := by
  have hρ0 : 0 < Real.sqrt E.r := Real.sqrt_pos.2 E.r_pos
  have hya : 0 ≤ ∑ u, E.y u := Finset.sum_nonneg fun u _ => (E.y_pos u).le
  have h := lintegral_abs_step hκ hσ hq hmodel E 0 m (fun _ => 1) c one_pos hya zero_le_one
    (by simpa using lintegral_dotN_zero hmodel E) (by simp)
  simp only [one_mul, zero_add] at h
  have hr : E.r ^ (m + 1) = E.r * (Real.sqrt E.r ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt E.r_pos.le, pow_succ']
  calc ∫⁻ ω, ENNReal.ofReal |incrN σ w q X E.r c m ω| ∂P
      = ∫⁻ ω, ENNReal.ofReal (1 / E.r ^ (m + 1)) *
          ENNReal.ofReal |dotN (X (m + 1) ω) c - dotN (X m ω) (matVec σ w q c)| ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.ofReal_mul (one_div_nonneg.2 (pow_nonneg E.r_pos.le _)), incrN, abs_div,
          abs_of_pos (pow_pos E.r_pos _)]
        ring_nf
    _ ≤ ENNReal.ofReal (1 / E.r ^ (m + 1)) * ENNReal.ofReal (Real.sqrt E.r ^ m *
          (σ * (∑ v, c v ^ 2) / E.ymin * (∑ u, E.y u) + 1 / 1) / 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right h _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (one_div_nonneg.2 (pow_nonneg E.r_pos.le _))]
        congr 1
        rw [hr]
        field_simp

private theorem summable_geom_div {C ρ : ℝ} (hρ : 1 < ρ) :
    Summable fun m : ℕ => C / ρ ^ m := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  exact ((summable_geometric_of_lt_one (inv_nonneg.2 hρ0.le)
    (inv_lt_one_of_one_lt₀ hρ)).mul_left C).congr fun m => by rw [inv_pow, div_eq_mul_inv]

private theorem aemeasurable_incrN (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (r : ℝ)
    (c : Genotype κ ℓ → ℝ) (m : ℕ) :
    AEMeasurable (fun ω => incrN σ w q X r c m ω) P :=
  aemeasurable_of_traj hmodel (m + 1) (fun tr => (dotN (tr (Fin.last (m + 1))) c -
    dotN (tr ⟨m, by omega⟩) (matVec σ w q c)) / r ^ (m + 1))

private theorem ae_summable_incrN [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ)
    (E : PerronData σ w q) (c : Genotype κ ℓ → ℝ) :
    ∀ᵐ ω ∂P, Summable fun m => |incrN σ w q X E.r c m ω| := by
  have hρ1 : 1 < Real.sqrt E.r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one E.one_lt
  set C := ((σ * (∑ v, c v ^ 2) / E.ymin) * (∑ u, E.y u) + 1) / (2 * E.r)
  have hC : 0 ≤ C := by
    have : 0 ≤ σ * (∑ v, c v ^ 2) / E.ymin * ∑ u, E.y u :=
      mul_nonneg (div_nonneg (mul_nonneg (by linarith)
        (Finset.sum_nonneg fun v _ => sq_nonneg _)) E.ymin_pos.le)
        (Finset.sum_nonneg fun u _ => (E.y_pos u).le)
    have := E.r_pos
    positivity
  have hmeas (m : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal |incrN σ w q X E.r c m ω|) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (aemeasurable_incrN hmodel E.r c m))
  have htot : ∫⁻ ω, ∑' m, ENNReal.ofReal |incrN σ w q X E.r c m ω| ∂P ≠ ∞ := by
    rw [lintegral_tsum hmeas]
    refine ne_top_of_le_ne_top ?_
      (tsum_le_tsum fun m => lintegral_abs_incrN_le hκ hσ hq hmodel E c m)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => div_nonneg hC (pow_nonneg (by positivity) _))
      (summable_geom_div hρ1)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) htot] with ω hω
  have := ENNReal.summable_toReal hω.ne
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using this

/-- **Borel–Cantelli for small populations.** On survival, the population size eventually
exceeds every bound. -/
private theorem ae_eventually_large [IsProbabilityMeasure P] (hσ : 1 < σ)
    (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ) (K : ℕ) :
    ∀ᵐ ω ∂P, ω ∈ survivalSet κ ℓ X → ∀ᶠ n in atTop, K ≤ totalPop κ ℓ (X n ω) := by
  let V : ℕ → Set Ω := fun n =>
    {ω | 0 < totalPop κ ℓ (X n ω) ∧ totalPop κ ℓ (X n ω) < K}
  let D : ℕ → Set Ω := fun n =>
    {ω | 0 < totalPop κ ℓ (X n ω) ∧ X (n + 1) ω = 0}
  set η := Real.exp (-σ) ^ K
  have hη : 0 < η := pow_pos (Real.exp_pos _) _
  have hDdisj : Pairwise fun i j => Disjoint (D i) (D j) := by
    have key (i j : ℕ) (hij : i < j) (ω : Ω) (hi : ω ∈ D i) (hj : ω ∈ D j) : False := by
      have h0 : totalPop κ ℓ (X (i + 1) ω) = 0 := by simp [totalPop, hi.2]
      have h1 := totalPop_succ_eq_zero hmodel h0 (j - (i + 1))
      rw [show i + 1 + (j - (i + 1)) = j by omega] at h1
      exact (Nat.pos_iff_ne_zero.1 hj.1) h1
    intro i j hij
    refine Set.disjoint_left.2 fun ω hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h ω hi hj
    · exact key j i h ω hj hi
  have hDmeas (n : ℕ) : NullMeasurableSet (D n) P := by
    have h := (aemeasurable_of_traj hmodel (n + 1) (fun tr => (tr ⟨n, by omega⟩,
      tr (Fin.last (n + 1))))).nullMeasurableSet_preimage
      (s := {p : (Genotype κ ℓ → ℕ) × (Genotype κ ℓ → ℕ) | 0 < totalPop κ ℓ p.1 ∧ p.2 = 0})
      (Set.to_countable _).measurableSet
    exact h
  have hD : ∑' n, P (D n) ≤ 1 :=
    (tsum_meas_le_meas_iUnion_of_disjoint₀ P hDmeas fun i j hij =>
      (hDdisj hij).aedisjoint).trans prob_le_one
  have hVD (n : ℕ) : ENNReal.ofReal η * P (V n) ≤ P (D n) := by
    let g : (Fin (n + 1) → Genotype κ ℓ → ℕ) → ℝ≥0∞ := fun tr =>
      if 0 < totalPop κ ℓ (tr (Fin.last n)) ∧ totalPop κ ℓ (tr (Fin.last n)) < K then 1 else 0
    have hVmeas : NullMeasurableSet (V n) P :=
      (aemeasurable_population hmodel n).nullMeasurableSet_preimage
        (s := {z | 0 < totalPop κ ℓ z ∧ totalPop κ ℓ z < K}) (Set.to_countable _).measurableSet
    have hgV (ω : Ω) : g (fun k => X k ω) = (V n).indicator 1 ω := by
      simp only [g, V, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      rfl
    calc ENNReal.ofReal η * P (V n) = ∫⁻ ω, g (fun k => X k ω) * ENNReal.ofReal η ∂P := by
          simp only [hgV]
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one₀ hVmeas,
            mul_comm]
      _ ≤ ∫⁻ ω, g (fun k => X k ω) *
            ENNReal.ofReal (Real.exp (-σ) ^ totalPop κ ℓ (X n ω)) ∂P := by
          refine lintegral_mono fun ω => ?_
          simp only [g]
          split_ifs with hc
          · simp only [one_mul]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (Real.exp_pos _).le
              (Real.exp_le_one_iff.2 (by linarith)) hc.2.le)
          · simp
      _ ≤ ∫⁻ ω, g (fun k => X k ω) *
            ({0} : Set (Genotype κ ℓ → ℕ)).indicator 1 (X (n + 1) ω) ∂P :=
          lintegral_extinct_step hσ hmodel n g
      _ ≤ ∫⁻ ω, (D n).indicator 1 ω ∂P := by
          refine lintegral_mono fun ω => ?_
          simp only [g]
          split_ifs with hc
          · by_cases h0 : X (n + 1) ω = 0
            · have hω : ω ∈ D n := ⟨hc.1, h0⟩
              simp [h0, Set.indicator_of_mem hω]
            · simp [h0]
          · simp
      _ = P (D n) := lintegral_indicator_one₀ (hDmeas n)
  have hV : ∑' n, P (V n) ≠ ∞ := by
    have h : ENNReal.ofReal η * ∑' n, P (V n) ≤ 1 := by
      rw [← ENNReal.tsum_mul_left]
      exact (tsum_le_tsum hVD).trans hD
    intro htop
    rw [htop, ENNReal.mul_top (by simpa using hη)] at h
    simp at h
  filter_upwards [ae_eventually_notMem hV] with ω hω hsurv
  filter_upwards [hω] with n hn
  by_contra hlt
  exact hn ⟨hsurv n, not_le.1 hlt⟩

end Process

/-! ### A contraction argument for the type frequencies -/

private theorem tendsto_zero_of_contract {d f : ℕ → ℝ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hd : ∀ m, 0 ≤ d m) (hf : Tendsto f atTop (𝓝 0))
    (hrec : ∀ m, d (m + 1) ≤ θ * d m + f m) : Tendsto d atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hη' : 0 < (1 - θ) * η / 2 := by
    have : 0 < 1 - θ := by linarith
    positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Metric.tendsto_nhds.1 hf) _ hη')
  have hg (k : ℕ) : max (d (N + k) - η / 2) 0 ≤ θ ^ k * max (d N - η / 2) 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hfk : f (N + k) < (1 - θ) * η / 2 := by
        have := hN (N + k) (by omega)
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans_lt this
      have h1 : d (N + k + 1) - η / 2 ≤ θ * max (d (N + k) - η / 2) 0 := by
        have := hrec (N + k)
        nlinarith [mul_nonneg hθ0 (sub_nonneg.2 (le_max_left (d (N + k) - η / 2) 0))]
      rw [← add_assoc]
      calc max (d (N + k + 1) - η / 2) 0 ≤ θ * max (d (N + k) - η / 2) 0 :=
            max_le h1 (mul_nonneg hθ0 (le_max_right _ _))
        _ ≤ θ * (θ ^ k * max (d N - η / 2) 0) := mul_le_mul_of_nonneg_left ih hθ0
        _ = θ ^ (k + 1) * max (d N - η / 2) 0 := by ring
  have htend : Tendsto (fun k => θ ^ k * max (d N - η / 2) 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (max (d N - η / 2) 0)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.1 htend) (η / 2) (by positivity))
  refine Filter.eventually_atTop.2 ⟨N + K, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hk := hK (K + k) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hθ0 _)
    (le_max_right _ _))] at hk
  have := hg (K + k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd _), show N + K + k = N + (K + k) by omega]
  linarith [le_max_left (d (N + (K + k)) - η / 2) 0]

/-- **Contraction of ratios.** If `t (m+1) = ∑ u, wt u · t m u + e m` with column-stochastic
weights bounded below by `δ > 0`, perturbations `e m → 0`, and a positive linear functional of
`t m` converging, then every coordinate converges to the corresponding constant. -/
private theorem tendsto_of_contraction {G : Type*} [Fintype G] [Nonempty G]
    (wt : G → G → ℝ) {δ : ℝ} (hδ : 0 < δ) (hw : ∀ u v, δ ≤ wt u v)
    (hw1 : ∀ v, ∑ u, wt u v = 1) (t e : ℕ → G → ℝ)
    (he : ∀ v, Tendsto (fun m => e m v) atTop (𝓝 0))
    (hrec : ∀ m v, t (m + 1) v = ∑ u, wt u v * t m u + e m v)
    (ρ : G → ℝ) (hρ : ∀ v, 0 < ρ v) {L : ℝ}
    (hS : Tendsto (fun m => ∑ v, ρ v * t m v) atTop (𝓝 L)) (v : G) :
    Tendsto (fun m => t m v) atTop (𝓝 (L / ∑ v, ρ v)) := by
  have hmax (m : ℕ) : ∃ u, ∀ u', t m u' ≤ t m u := by
    obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ (t m) Finset.univ_nonempty
    exact ⟨u, fun u' => hu u' (Finset.mem_univ _)⟩
  have hmin (m : ℕ) : ∃ u, ∀ u', t m u ≤ t m u' := by
    obtain ⟨u, -, hu⟩ := Finset.exists_min_image Finset.univ (t m) Finset.univ_nonempty
    exact ⟨u, fun u' => hu u' (Finset.mem_univ _)⟩
  choose umax humax using hmax
  choose umin humin using hmin
  let d : ℕ → ℝ := fun m => t m (umax m) - t m (umin m)
  have hd (m : ℕ) : 0 ≤ d m := sub_nonneg.2 (humax m _)
  let Eb : ℕ → ℝ := fun m => ∑ v, |e m v|
  have hEb (m : ℕ) (v : G) : |e m v| ≤ Eb m :=
    Finset.single_le_sum (f := fun v => |e m v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
  have hwnn (u v : G) : 0 ≤ wt u v := hδ.le.trans (hw u v)
  have havg_le (m : ℕ) (v : G) : ∑ u, wt u v * t m u ≤ t m (umax m) - δ * d m := by
    have hsum : ∑ u, wt u v * t m u = t m (umax m) - ∑ u, wt u v * (t m (umax m) - t m u) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      ring
    have hsingle := Finset.single_le_sum (f := fun u => wt u v * (t m (umax m) - t m u))
      (fun u _ => mul_nonneg (hwnn u v) (sub_nonneg.2 (humax m u))) (Finset.mem_univ (umin m))
    have : δ * d m ≤ wt (umin m) v * (t m (umax m) - t m (umin m)) :=
      mul_le_mul_of_nonneg_right (hw _ v) (hd m)
    linarith
  have havg_ge (m : ℕ) (v : G) : t m (umin m) + δ * d m ≤ ∑ u, wt u v * t m u := by
    have hsum : ∑ u, wt u v * t m u = t m (umin m) + ∑ u, wt u v * (t m u - t m (umin m)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      ring
    have hsingle := Finset.single_le_sum (f := fun u => wt u v * (t m u - t m (umin m)))
      (fun u _ => mul_nonneg (hwnn u v) (sub_nonneg.2 (humin m u))) (Finset.mem_univ (umax m))
    have : δ * d m ≤ wt (umax m) v * (t m (umax m) - t m (umin m)) :=
      mul_le_mul_of_nonneg_right (hw _ v) (hd m)
    linarith
  set θ := max (1 - 2 * δ) 0
  have hdrec (m : ℕ) : d (m + 1) ≤ θ * d m + 2 * Eb m := by
    have h1 := hrec m (umax (m + 1))
    have h2 := hrec m (umin (m + 1))
    have h3 := havg_le m (umax (m + 1))
    have h4 := havg_ge m (umin (m + 1))
    have h5 := (le_abs_self _).trans (hEb m (umax (m + 1)))
    have h6 := (neg_abs_le _).trans' (neg_le_neg (hEb m (umin (m + 1))))
    have h7 : (1 - 2 * δ) * d m ≤ θ * d m := mul_le_mul_of_nonneg_right (le_max_left _ _) (hd m)
    simp only [d] at h7 ⊢
    linarith
  have hEb0 : Tendsto (fun m => 2 * Eb m) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun v _ => (he v).abs
    simp only [abs_zero, Finset.sum_const_zero] at h
    simpa using h.const_mul 2
  have hd0 : Tendsto d atTop (𝓝 0) :=
    tendsto_zero_of_contract (le_max_right _ _) (max_lt (by linarith) zero_lt_one) hd hEb0 hdrec
  set Sρ := ∑ v, ρ v
  have hSρ : 0 < Sρ := Finset.sum_pos (fun v _ => hρ v) Finset.univ_nonempty
  have hdev (m : ℕ) : ‖t m v - (∑ v, ρ v * t m v) / Sρ‖ ≤ d m := by
    have hup : (∑ v, ρ v * t m v) / Sρ ≤ t m (umax m) := by
      rw [div_le_iff₀ hSρ]
      simp only [Sρ, Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ => by
        rw [mul_comm (ρ u)]
        exact mul_le_mul_of_nonneg_right (humax m u) (hρ u).le
    have hlo : t m (umin m) ≤ (∑ v, ρ v * t m v) / Sρ := by
      rw [le_div_iff₀ hSρ]
      simp only [Sρ, Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ => by
        rw [mul_comm (ρ u)]
        exact mul_le_mul_of_nonneg_right (humin m u) (hρ u).le
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    have := humax m v
    have := humin m v
    simp only [d]
    constructor <;> linarith
  have hsq := squeeze_zero_norm hdev hd0
  have h2 := (hS.div_const Sρ).add hsq
  rw [add_zero] at h2
  exact h2.congr fun m => by ring

private theorem classFreq_tendsto_of_scaled_population {κ ℓ : ℕ} (w : Genotype κ ℓ) (k : ℕ)
    (X : ℕ → Genotype κ ℓ → ℕ) {d : ℕ → ℝ} (hd : ∀ n, d n ≠ 0) {W : ℝ} (hW : 0 < W)
    {x : Genotype κ ℓ → ℝ} (hx : (∑ v, x v) = 1)
    (hlim : ∀ v, Tendsto (fun n => (X n v : ℝ) / d n) atTop (𝓝 (W * x v))) :
    Tendsto (fun n => classFreq κ ℓ w k (X n)) atTop
      (𝓝 (∑ v ∈ hammingClass κ ℓ w k, x v)) := by
  have hnum := tendsto_finsetSum (hammingClass κ ℓ w k) fun v _ => hlim v
  have hden := tendsto_finsetSum Finset.univ fun v _ => hlim v
  simp only [← Finset.sum_div, ← Finset.mul_sum, hx, mul_one] at hnum hden
  have h := hnum.div hden hW.ne'
  rw [mul_div_cancel_left₀ _ hW.ne'] at h
  refine h.congr fun n => ?_
  rw [Pi.div_apply, classFreq, totalPop, Nat.cast_sum, div_div_div_cancel_right₀ (hd n)]

/-! ### The limit on survival -/

private theorem telescope_limit {a b : ℕ → ℝ} (hab : ∀ m, a (m + 1) - a m = b m)
    (hb : Summable fun m => |b m|) :
    Tendsto a atTop (𝓝 (a 0 + ∑' m, b m)) ∧
      ∀ n, |a 0 + ∑' m, b m - a n| ≤ ∑' k, |b (k + n)| := by
  have hb' : Summable b := hb.of_abs
  have hpart (n : ℕ) : a n = a 0 + ∑ m ∈ Finset.range n, b m := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← hab n]
      linarith
  refine ⟨?_, fun n => ?_⟩
  · exact (hb'.hasSum.tendsto_sum_nat.const_add (a 0)).congr fun n => (hpart n).symm
  · have hs : Summable fun k => |b (k + n)| := (summable_nat_add_iff n).2 hb
    rw [hpart n, ← hb'.sum_add_tsum_nat_add n]
    calc |a 0 + (∑ m ∈ Finset.range n, b m + ∑' k, b (k + n)) -
          (a 0 + ∑ m ∈ Finset.range n, b m)| = ‖∑' k, b (k + n)‖ := by
          rw [Real.norm_eq_abs]
          congr 1
          ring
      _ ≤ ∑' k, ‖b (k + n)‖ := norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hs)
      _ = ∑' k, |b (k + n)| := by simp only [Real.norm_eq_abs]

private theorem tsum_geom_div {C ρ : ℝ} (hρ : 1 < ρ) :
    ∑' k : ℕ, C / ρ ^ k = C * (ρ / (ρ - 1)) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have h (k : ℕ) : C / ρ ^ k = C * ρ⁻¹ ^ k := by rw [inv_pow, div_eq_mul_inv]
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.2 hρ0.le) (inv_lt_one_of_one_lt₀ hρ)]
  have : ρ - 1 ≠ 0 := by linarith
  field_simp

private theorem one_lt_sqrt {r : ℝ} (hr : 1 < r) : 1 < Real.sqrt r := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt zero_le_one hr

/-- The normalized martingale `⟨X m, y⟩ / r^m`. -/
private noncomputable def Sseq {Ω : Type*} {κ ℓ : ℕ} (y : Genotype κ ℓ → ℝ) (r : ℝ)
    (X : ℕ → Ω → Genotype κ ℓ → ℕ) (m : ℕ) (ω : Ω) : ℝ :=
  dotN (X m ω) y / r ^ m

private theorem Sseq_succ {Ω : Type*} {σ q : ℝ} {κ ℓ : ℕ} {w : Genotype κ ℓ}
    (E : PerronData σ w q) (X : ℕ → Ω → Genotype κ ℓ → ℕ) (m : ℕ) (ω : Ω) :
    Sseq E.y E.r X (m + 1) ω - Sseq E.y E.r X m ω = incrN σ w q X E.r E.y m ω := by
  simp only [Sseq, incrN, dotN_matVec_y]
  have := E.r_pos.ne'
  field_simp
  ring

private theorem Sseq_nonneg {Ω : Type*} {σ q : ℝ} {κ ℓ : ℕ} {w : Genotype κ ℓ}
    (E : PerronData σ w q) (X : ℕ → Ω → Genotype κ ℓ → ℕ) (m : ℕ) (ω : Ω) :
    0 ≤ Sseq E.y E.r X m ω :=
  div_nonneg (dotN_nonneg _ fun v => (E.y_pos v).le) (pow_nonneg E.r_pos.le _)

private theorem dotN_X0 {Ω : Type*} {κ ℓ : ℕ} {X : ℕ → Ω → Genotype κ ℓ → ℕ}
    {u₀ : Genotype κ ℓ} {ω : Ω} (hω : X 0 ω u₀ = 1 ∧ ∀ u, u ≠ u₀ → X 0 ω u = 0)
    (c : Genotype κ ℓ → ℝ) : dotN (X 0 ω) c = c u₀ := by
  have hX (u : Genotype κ ℓ) : (X 0 ω u : ℝ) * c u = if u = u₀ then c u₀ else 0 := by
    by_cases hu : u = u₀
    · subst hu
      simp [hω.1]
    · simp [hω.2 u hu, hu]
  simp only [dotN, hX, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {κ ℓ : ℕ} {σ q : ℝ}
  {w : Genotype κ ℓ} {X : ℕ → Ω → Genotype κ ℓ → ℕ} {ξ : ℕ → Genotype κ ℓ → ℕ → Ω → ℕ}
  {μ : ℕ → Genotype κ ℓ → ℕ → ℕ → Ω → Genotype κ ℓ}

/-- **Markov bound for a vanishing limit.** Large populations at generation `n` rarely lead to
a vanishing martingale limit. -/
private theorem measure_W_zero_le [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ)
    (E : PerronData σ w q) {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    P {ω | Summable (fun m => |incrN σ w q X E.r E.y m ω|) ∧
        Sseq E.y E.r X 0 ω + ∑' m, incrN σ w q X E.r E.y m ω = 0 ∧
        N ^ 2 ≤ totalPop κ ℓ (X n ω)} ≤
      ENNReal.ofReal ((σ * (∑ v, E.y v ^ 2) / E.ymin + 1 / E.ymin) / (2 * E.r) *
        (Real.sqrt E.r / (Real.sqrt E.r - 1)) / N) := by
  set ρ := Real.sqrt E.r
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 E.r_pos
  have hρ1 : 1 < ρ := one_lt_sqrt E.one_lt
  set Q := σ * (∑ v, E.y v ^ 2) / E.ymin
  have hQ : 0 ≤ Q := div_nonneg (mul_nonneg (by linarith)
    (Finset.sum_nonneg fun v _ => sq_nonneg _)) E.ymin_pos.le
  set C₁ := (Q + 1 / E.ymin) / (2 * E.r)
  have hC₁ : 0 ≤ C₁ :=
    div_nonneg (add_nonneg hQ (one_div_nonneg.2 E.ymin_pos.le)) (by linarith [E.r_pos])
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : (0 : ℝ) < E.ymin * (N : ℝ) ^ 2 := mul_pos E.ymin_pos (pow_pos hNr 2)
  have hrn : (0 : ℝ) ≤ E.r ^ n := pow_nonneg E.r_pos.le n
  let h : (Genotype κ ℓ → ℕ) → ℝ≥0∞ := fun z =>
    if N ^ 2 ≤ totalPop κ ℓ z then ENNReal.ofReal (E.r ^ n / dotN z E.y) else 0
  have hdpos (z : Genotype κ ℓ → ℕ) (hz : N ^ 2 ≤ totalPop κ ℓ z) :
      E.ymin * N ^ 2 ≤ dotN z E.y := by
    have h1 := totalPop_le_dotN E z
    have h2 : (N : ℝ) ^ 2 ≤ totalPop κ ℓ z := by exact_mod_cast hz
    nlinarith [E.ymin_pos]
  have ha : ∫⁻ ω, h (X n ω) * ENNReal.ofReal (dotN (X n ω) E.y) ∂P ≤
      ENNReal.ofReal (E.r ^ n) := by
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (E.r ^ n) ∂P := lintegral_mono fun ω => by
          simp only [h]
          split_ifs with hz
          · have hd := hK.trans_le (hdpos _ hz)
            rw [← ENNReal.ofReal_mul (div_nonneg hrn hd.le), div_mul_cancel₀ _ hd.ne']
          · simp
      _ = _ := by simp
  have hb : ∫⁻ ω, h (X n ω) ∂P ≤ ENNReal.ofReal (E.r ^ n / (E.ymin * N ^ 2)) := by
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (E.r ^ n / (E.ymin * N ^ 2)) ∂P := lintegral_mono fun ω => by
          simp only [h]
          split_ifs with hz
          · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hrn hK (hdpos _ hz))
          · exact zero_le
      _ = _ := by simp
  have hterm (k : ℕ) : ∫⁻ ω, h (X n ω) * ENNReal.ofReal |incrN σ w q X E.r E.y (n + k) ω| ∂P ≤
      ENNReal.ofReal (C₁ / N / ρ ^ k) := by
    have habs := lintegral_abs_step hκ hσ hq hmodel E n k h E.y (τ := 1 / N) (by positivity)
      hrn (div_nonneg hrn hK.le) ha hb
    have hr : E.r ^ (n + k + 1) = E.r ^ n * E.r * (ρ ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt E.r_pos.le, pow_succ, pow_add]
      ring
    calc _ = ∫⁻ ω, ENNReal.ofReal (1 / E.r ^ (n + k + 1)) * (h (X n ω) * ENNReal.ofReal
            |dotN (X (n + k + 1) ω) E.y - dotN (X (n + k) ω) (matVec σ w q E.y)|) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [mul_left_comm, ← ENNReal.ofReal_mul (one_div_nonneg.2 (pow_nonneg E.r_pos.le _)),
            incrN, abs_div, abs_of_pos (pow_pos E.r_pos _)]
          ring_nf
      _ ≤ ENNReal.ofReal (1 / E.r ^ (n + k + 1)) * ENNReal.ofReal (ρ ^ k *
            (1 / N * Q * E.r ^ n + E.r ^ n / (E.ymin * N ^ 2) / (1 / N)) / 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right habs _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (one_div_nonneg.2 (pow_nonneg E.r_pos.le _))]
          congr 1
          rw [hr]
          simp only [C₁]
          have := E.ymin_pos.ne'
          have := E.r_pos.ne'
          field_simp
  let F : Ω → ℝ≥0∞ := fun ω =>
    ∑' k, h (X n ω) * ENNReal.ofReal |incrN σ w q X E.r E.y (n + k) ω|
  have hmeas (k : ℕ) : AEMeasurable (fun ω =>
      h (X n ω) * ENNReal.ofReal |incrN σ w q X E.r E.y (n + k) ω|) P :=
    ((measurable_of_countable h).comp_aemeasurable (aemeasurable_population hmodel n)).mul
      (ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable
        (aemeasurable_incrN hmodel E.r E.y (n + k))))
  have hsub : {ω | Summable (fun m => |incrN σ w q X E.r E.y m ω|) ∧
      Sseq E.y E.r X 0 ω + ∑' m, incrN σ w q X E.r E.y m ω = 0 ∧
      N ^ 2 ≤ totalPop κ ℓ (X n ω)} ⊆ {ω | 1 ≤ F ω} := by
    rintro ω ⟨hsum, hW, hlarge⟩
    obtain ⟨-, hdist⟩ := telescope_limit (a := fun m => Sseq E.y E.r X m ω)
      (fun m => Sseq_succ E X m ω) hsum
    have hdp : 0 < dotN (X n ω) E.y := hK.trans_le (hdpos _ hlarge)
    have h1 := hdist n
    rw [hW, zero_sub, abs_neg, abs_of_nonneg (Sseq_nonneg E X n ω)] at h1
    have hs : Summable fun k => |incrN σ w q X E.r E.y (n + k) ω| :=
      ((summable_nat_add_iff n).2 hsum).congr fun k => by rw [add_comm]
    have h1' : Sseq E.y E.r X n ω ≤ ∑' k, |incrN σ w q X E.r E.y (n + k) ω| :=
      h1.trans_eq (tsum_congr fun k => by rw [add_comm])
    simp only [Set.mem_ofPred_eq, F, h, hlarge, ite_true]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k => abs_nonneg _) hs,
      ← ENNReal.ofReal_mul (div_nonneg hrn hdp.le), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc (1 : ℝ) = E.r ^ n / dotN (X n ω) E.y * Sseq E.y E.r X n ω := by
          simp only [Sseq]
          have := (pow_pos E.r_pos n).ne'
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1' (div_nonneg hrn hdp.le)
  calc _ ≤ P {ω | 1 ≤ F ω} := measure_mono hsub
    _ ≤ ∫⁻ ω, F ω ∂P := by simpa using mul_meas_ge_le_lintegral₀ (AEMeasurable.tsum hmeas) 1
    _ = ∑' k, ∫⁻ ω, h (X n ω) * ENNReal.ofReal |incrN σ w q X E.r E.y (n + k) ω| ∂P :=
        lintegral_tsum hmeas
    _ ≤ ∑' k, ENNReal.ofReal (C₁ / N / ρ ^ k) := tsum_le_tsum hterm
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (div_nonneg hC₁ hNr.le)
          (pow_nonneg hρ0.le _)) (summable_geom_div hρ1), tsum_geom_div hρ1]
        congr 1
        ring

private theorem ae_W_ne_zero [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ)
    (E : PerronData σ w q) :
    ∀ᵐ ω ∂P, ω ∈ survivalSet κ ℓ X → Summable (fun m => |incrN σ w q X E.r E.y m ω|) →
      Sseq E.y E.r X 0 ω + ∑' m, incrN σ w q X E.r E.y m ω ≠ 0 := by
  set C := (σ * (∑ v, E.y v ^ 2) / E.ymin + 1 / E.ymin) / (2 * E.r) *
    (Real.sqrt E.r / (Real.sqrt E.r - 1))
  let Z : Set Ω := {ω | ω ∈ survivalSet κ ℓ X ∧
    Summable (fun m => |incrN σ w q X E.r E.y m ω|) ∧
    Sseq E.y E.r X 0 ω + ∑' m, incrN σ w q X E.r E.y m ω = 0}
  suffices hZ : P Z = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ] with ω hω hs hsum hW
    exact hω ⟨hs, hsum, hW⟩
  have hbound (N : ℕ) (hN : 1 ≤ N) : P Z ≤ ENNReal.ofReal (C / N) := by
    let B : ℕ → Set Ω := fun n => {ω | Summable (fun m => |incrN σ w q X E.r E.y m ω|) ∧
      Sseq E.y E.r X 0 ω + ∑' m, incrN σ w q X E.r E.y m ω = 0 ∧
      N ^ 2 ≤ totalPop κ ℓ (X n ω)}
    let F : ℕ → Set Ω := fun n₀ => ⋂ n ≥ n₀, B n
    have hmono : Monotone F := fun a b hab ω hω => by
      simp only [F, Set.mem_iInter] at hω ⊢
      exact fun n hn => hω n (hab.trans hn)
    have hZF : Z ≤ᵐ[P] ⋃ n₀, F n₀ := by
      filter_upwards [ae_eventually_large hσ hmodel (N ^ 2)] with ω hω hZω
      obtain ⟨hs, hsum, hW⟩ := hZω
      obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (hω hs)
      exact Set.mem_iUnion.2 ⟨n₀, Set.mem_iInter₂.2 fun n hn => ⟨hsum, hW, hn₀ n hn⟩⟩
    calc P Z ≤ P (⋃ n₀, F n₀) := measure_mono_ae hZF
      _ = ⨆ n₀, P (F n₀) := hmono.measure_iUnion
      _ ≤ ENNReal.ofReal (C / N) := iSup_le fun n₀ =>
          (measure_mono (Set.iInter₂_subset n₀ le_rfl)).trans
            (measure_W_zero_le hκ hσ hq hmodel E hN n₀)
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (C / N)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat C)
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, hbound⟩))

private theorem survival_pos [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ)
    (E : PerronData σ w q) : 0 < P.real (survivalSet κ ℓ X) := by
  obtain ⟨u₀, hu₀⟩ := hmodel.1
  set ρ := Real.sqrt E.r
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 E.r_pos
  have hρ1 : 1 < ρ := one_lt_sqrt E.one_lt
  set C := ((σ * (∑ v, E.y v ^ 2) / E.ymin) * (∑ u, E.y u) + 1) / (2 * E.r)
  have hC : 0 ≤ C := by
    have : 0 ≤ σ * (∑ v, E.y v ^ 2) / E.ymin * ∑ u, E.y u :=
      mul_nonneg (div_nonneg (mul_nonneg (by linarith)
        (Finset.sum_nonneg fun v _ => sq_nonneg _)) E.ymin_pos.le)
        (Finset.sum_nonneg fun u _ => (E.y_pos u).le)
    exact div_nonneg (by linarith) (by linarith [E.r_pos])
  have hD : 0 ≤ C * (ρ / (ρ - 1)) := mul_nonneg hC (div_nonneg hρ0.le (by linarith))
  have htend : Tendsto (fun n : ℕ => C * (ρ / (ρ - 1)) / ρ ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hρ0.le)
      (inv_lt_one_of_one_lt₀ hρ1)).const_mul (C * (ρ / (ρ - 1)))
    rw [mul_zero] at this
    exact this.congr fun n => by rw [inv_pow, ← div_eq_mul_inv]
  obtain ⟨n, hn⟩ := (htend.eventually_lt_const (E.y_pos u₀)).exists
  have hmean : ∫⁻ ω, ENNReal.ofReal (Sseq E.y E.r X n ω) ∂P = ENNReal.ofReal (E.y u₀) := by
    have h0 : ∫⁻ ω, ENNReal.ofReal (dotN (X 0 ω) E.y) ∂P = ENNReal.ofReal (E.y u₀) := by
      rw [lintegral_congr_ae (hu₀.mono fun ω hω => by rw [dotN_X0 hω])]
      simp
    have hit := lintegral_dotN_iter hκ hσ hq hmodel E 0 (fun _ => 1) n
    simp only [one_mul, zero_add] at hit
    have hinv : (0 : ℝ) ≤ 1 / E.r ^ n := one_div_nonneg.2 (pow_nonneg E.r_pos.le _)
    calc ∫⁻ ω, ENNReal.ofReal (Sseq E.y E.r X n ω) ∂P = ∫⁻ ω, ENNReal.ofReal (1 / E.r ^ n) *
          ENNReal.ofReal (dotN (X n ω) E.y) ∂P := lintegral_congr fun ω => by
          rw [← ENNReal.ofReal_mul hinv, Sseq, one_div_mul_eq_div]
      _ = ENNReal.ofReal (E.y u₀) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hit, h0, ← mul_assoc,
            ← ENNReal.ofReal_mul hinv, one_div_mul_cancel (pow_ne_zero _ E.r_pos.ne'),
            ENNReal.ofReal_one, one_mul]
  have htail : ∑' k, ∫⁻ ω, ENNReal.ofReal |incrN σ w q X E.r E.y (n + k) ω| ∂P ≤
      ENNReal.ofReal (C * (ρ / (ρ - 1)) / ρ ^ n) := by
    calc _ ≤ ∑' k, ENNReal.ofReal (C / ρ ^ n / ρ ^ k) := tsum_le_tsum fun k => by
          refine (lintegral_abs_incrN_le hκ hσ hq hmodel E E.y (n + k)).trans_eq ?_
          congr 1
          rw [pow_add]
          simp only [C]
          ring
      _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (div_nonneg hC
            (pow_nonneg hρ0.le _)) (pow_nonneg hρ0.le _)) (summable_geom_div hρ1),
            tsum_geom_div hρ1]
          congr 1
          ring
  by_contra hcon
  have hP0 : P (survivalSet κ ℓ X) = 0 := by
    have h := le_antisymm (not_lt.1 hcon) measureReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right (measure_ne_top P _)
  have hbound : ∀ᵐ ω ∂P, ENNReal.ofReal (Sseq E.y E.r X n ω) ≤
      ∑' k, ENNReal.ofReal |incrN σ w q X E.r E.y (n + k) ω| := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hP0,
      ae_summable_incrN hκ hσ hq hmodel E E.y] with ω hω hsum
    simp only [survivalSet, Set.mem_ofPred_eq, not_forall, not_lt, Nat.le_zero] at hω
    obtain ⟨n₀, hn₀⟩ := hω
    obtain ⟨htend', hdist⟩ := telescope_limit (a := fun m => Sseq E.y E.r X m ω)
      (fun m => Sseq_succ E X m ω) hsum
    have hev : ∀ᶠ m in atTop, Sseq E.y E.r X m ω = 0 := by
      filter_upwards [Filter.eventually_ge_atTop n₀] with m hm
      have h0 := totalPop_succ_eq_zero hmodel hn₀ (m - n₀)
      rw [show n₀ + (m - n₀) = m by omega] at h0
      simp [Sseq, dotN, totalPop_eq_zero h0]
    have hW : Sseq E.y E.r X 0 ω + ∑' m, incrN σ w q X E.r E.y m ω = 0 :=
      tendsto_nhds_unique htend' (tendsto_const_nhds.congr' (hev.mono fun m hm => hm.symm))
    have h1 := hdist n
    rw [hW, zero_sub, abs_neg, abs_of_nonneg (Sseq_nonneg E X n ω)] at h1
    have hs : Summable fun k => |incrN σ w q X E.r E.y (n + k) ω| :=
      ((summable_nat_add_iff n).2 hsum).congr fun k => by rw [add_comm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => abs_nonneg _) hs]
    exact ENNReal.ofReal_le_ofReal (h1.trans_eq (tsum_congr fun k => by rw [add_comm]))
  have hmeas (k : ℕ) : AEMeasurable (fun ω =>
      ENNReal.ofReal |incrN σ w q X E.r E.y (n + k) ω|) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable
      (aemeasurable_incrN hmodel E.r E.y (n + k)))
  have hle : ENNReal.ofReal (E.y u₀) ≤ ENNReal.ofReal (C * (ρ / (ρ - 1)) / ρ ^ n) :=
    calc ENNReal.ofReal (E.y u₀) = ∫⁻ ω, ENNReal.ofReal (Sseq E.y E.r X n ω) ∂P := hmean.symm
      _ ≤ ∫⁻ ω, ∑' k, ENNReal.ofReal |incrN σ w q X E.r E.y (n + k) ω| ∂P :=
          lintegral_mono_ae hbound
      _ = ∑' k, ∫⁻ ω, ENNReal.ofReal |incrN σ w q X E.r E.y (n + k) ω| ∂P :=
          lintegral_tsum hmeas
      _ ≤ _ := htail
  rw [ENNReal.ofReal_le_ofReal_iff (div_nonneg hD (pow_nonneg hρ0.le _))] at hle
  linarith

/-- On survival, the type frequencies of one process converge almost surely to the normalized
left Perron eigenvector. -/
private theorem process_limit [IsProbabilityMeasure P] (hκ : 2 ≤ κ) (hσ : 1 < σ)
    (hq : 0 < q ∧ q < 1) (hmodel : IsSharpPeakProcess P κ ℓ σ q w X ξ μ)
    (E : PerronData σ w q) (k : ℕ) :
    ∀ᵐ ω ∂P, ω ∈ survivalSet κ ℓ X → Tendsto (fun n => classFreq κ ℓ w k (X n ω)) atTop
      (𝓝 (∑ v ∈ hammingClass κ ℓ w k, E.x v)) := by
  let ev : Genotype κ ℓ → Genotype κ ℓ → ℝ := fun v u => if u = v then 1 else 0
  have hgood' : ∀ᵐ ω ∂P, ∀ v, Summable fun m => |incrN σ w q X E.r (ev v) m ω| :=
    ae_all_iff.2 fun v => ae_summable_incrN hκ hσ hq hmodel E (ev v)
  filter_upwards [ae_summable_incrN hκ hσ hq hmodel E E.y, hgood',
    ae_W_ne_zero hκ hσ hq hmodel E] with ω hy hv hW hsurv
  have : Nonempty (Genotype κ ℓ) := ⟨w⟩
  obtain ⟨htend, -⟩ := telescope_limit (a := fun m => Sseq E.y E.r X m ω)
      (fun m => Sseq_succ E X m ω) hy
  set W := Sseq E.y E.r X 0 ω + ∑' m, incrN σ w q X E.r E.y m ω
  have hWpos : 0 < W :=
    lt_of_le_of_ne (ge_of_tendsto' htend fun m => Sseq_nonneg E X m ω) (Ne.symm (hW hsurv hy))
  let A : Genotype κ ℓ → Genotype κ ℓ → ℝ := fun u v =>
    fitness σ w u * mutationKernel κ ℓ q u v
  have hA (u v : Genotype κ ℓ) : 0 < A u v :=
    mul_pos (lt_of_lt_of_le zero_lt_one (by unfold fitness; split_ifs <;> linarith))
      (mutationKernel_pos hκ hq u v)
  let wt : Genotype κ ℓ → Genotype κ ℓ → ℝ := fun u v => E.x u * A u v / (E.r * E.x v)
  have hwt (u v : Genotype κ ℓ) : 0 < wt u v :=
    div_pos (mul_pos (E.x_pos u) (hA u v)) (mul_pos E.r_pos (E.x_pos v))
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ
    (fun p : Genotype κ ℓ × Genotype κ ℓ => wt p.1 p.2) Finset.univ_nonempty
  have hw1 (v : Genotype κ ℓ) : ∑ u, wt u v = 1 := by
    simp only [wt, ← Finset.sum_div]
    rw [show ∑ u, E.x u * A u v = E.r * E.x v from E.left v]
    exact div_self (mul_pos E.r_pos (E.x_pos v)).ne'
  let t : ℕ → Genotype κ ℓ → ℝ := fun m v => (X m ω v : ℝ) / E.r ^ m / E.x v
  let e : ℕ → Genotype κ ℓ → ℝ := fun m v => incrN σ w q X E.r (ev v) m ω / E.x v
  have he (v : Genotype κ ℓ) : Tendsto (fun m => e m v) atTop (𝓝 0) := by
    have h' : Tendsto (fun m => incrN σ w q X E.r (ev v) m ω) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m => le_of_eq (Real.norm_eq_abs _)) (hv v).tendsto_atTop_zero
    simpa using h'.div_const (E.x v)
  have hdot_ev (z : Genotype κ ℓ → ℕ) (v : Genotype κ ℓ) : dotN z (ev v) = z v := by
    simp [dotN, ev]
  have hdot_mat (z : Genotype κ ℓ → ℕ) (v : Genotype κ ℓ) :
      dotN z (matVec σ w q (ev v)) = ∑ u, (z u : ℝ) * A u v := by
    simp [dotN, matVec, ev, A]
  have hrec (m : ℕ) (v : Genotype κ ℓ) : t (m + 1) v = ∑ u, wt u v * t m u + e m v := by
    have hxv := (E.x_pos v).ne'
    have hr := E.r_pos.ne'
    have hterm (u : Genotype κ ℓ) : wt u v * t m u =
        (X m ω u : ℝ) * A u v / E.r ^ (m + 1) / E.x v := by
      simp only [wt, t]
      have := (E.x_pos u).ne'
      field_simp
      ring
    simp only [Finset.sum_congr rfl fun u _ => hterm u, ← Finset.sum_div, e, incrN, hdot_ev,
      hdot_mat, t]
    field_simp
    ring
  let ρv : Genotype κ ℓ → ℝ := fun v => E.x v * E.y v
  have hS : Tendsto (fun m => ∑ v, ρv v * t m v) atTop (𝓝 W) := by
    refine htend.congr fun m => ?_
    simp only [Sseq, dotN, ρv, t, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := (E.x_pos v).ne'
    field_simp
  have hlim (v : Genotype κ ℓ) : Tendsto (fun n => (X n ω v : ℝ) / E.r ^ n) atTop
      (𝓝 (W / (∑ v, ρv v) * E.x v)) := by
    have h := (tendsto_of_contraction wt (hwt p.1 p.2) (fun u v => hp (u, v)
      (Finset.mem_univ _)) hw1 t e he hrec ρv (fun v => mul_pos (E.x_pos v) (E.y_pos v))
      hS v).mul_const (E.x v)
    refine h.congr fun m => ?_
    simp only [t]
    have := (E.x_pos v).ne'
    field_simp
  exact classFreq_tendsto_of_scaled_population w k (fun n => X n ω)
    (fun n => pow_ne_zero _ E.r_pos.ne')
    (div_pos hWpos (Finset.sum_pos (fun v _ => mul_pos (E.x_pos v) (E.y_pos v))
      Finset.univ_nonempty)) E.x_sum hlim

end Process

/-- **Quasispecies distribution of the sharp-peak Galton–Watson process.**
Fix an alphabet size `κ ≥ 2`, and genome lengths `ℓ ≥ 1` and mutation probabilities
`0 < q < 1` along a sequence with `ℓ → ∞`, `q → 0` and `ℓq → a ∈ (0,∞)`. Starting from one
individual, each individual of type `u` has Poisson(`A(u)`) children with `A(w*) = σ > 1`
and `A = 1` elsewhere, mutating independently per locus with probability `q`.
The process survives with positive probability. Conditionally on non-extinction, for each
Hamming class `k` and each term of the sequence, the class frequency converges almost surely,
as the generation `n → ∞`, to a deterministic limit `L`; along the sequence these limits tend
to `0` for every `k` when `σe^{-a} ≤ 1`, and to the quasispecies weights
`(σe^{-a}-1)(a^k/k!)∑_{i≥1}i^k/σ^i` when `σe^{-a} > 1`.

The single-individual initial condition follows the source model section, and
the almost-sure inner limits follow its appeal to the multitype Galton–Watson
limit theory; frequencies and the series are totalized as above.

Source: J. Dalmau, "The distribution of the quasispecies for a Galton–Watson
process on the sharp peak landscape", Journal of Applied Probability 53(2) (2016),
606–613, https://doi.org/10.1017/jpr.2016.25; arXiv:1411.4488v4, §2 pp. 4–5 (model)
and Theorem 1, §3 p. 6, https://doi.org/10.48550/arXiv.1411.4488. -/
public theorem quasispecies_sharp_peak
    (κ : ℕ) (hκ : 2 ≤ κ)
    (σ a : ℝ) (hσ : 1 < σ) (ha : 0 < a)
    (ℓ : ℕ → ℕ) (q : ℕ → ℝ)
    (hℓ : Tendsto ℓ atTop atTop)
    (hq : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun j => (ℓ j : ℝ) * q j) atTop (𝓝 a))
    (hℓpos : ∀ j, 1 ≤ ℓ j)
    (hqmem : ∀ j, 0 < q j ∧ q j < 1)
    (Ω : ℕ → Type*) [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (P j)]
    (wstar : ∀ j, Genotype κ (ℓ j))
    (X : ∀ j, ℕ → Ω j → (Genotype κ (ℓ j) → ℕ))
    (ξ : ∀ j, ℕ → Genotype κ (ℓ j) → ℕ → Ω j → ℕ)
    (μ : ∀ j, ℕ → Genotype κ (ℓ j) → ℕ → ℕ → Ω j → Genotype κ (ℓ j))
    (hmodel : ∀ j, IsSharpPeakProcess (P j) κ (ℓ j) σ (q j) (wstar j)
      (X j) (ξ j) (μ j)) :
    (∀ j, 0 < (P j).real (survivalSet κ (ℓ j) (X j))) ∧
      (σ * Real.exp (-a) ≤ 1 →
        ∀ k, ∃ L : ℕ → ℝ,
          (∀ j, ∀ᵐ ω ∂(ProbabilityTheory.cond (P j)
            (survivalSet κ (ℓ j) (X j))),
            Tendsto (fun n => classFreq κ (ℓ j) (wstar j) k (X j n ω))
              atTop (𝓝 (L j))) ∧
          Tendsto L atTop (𝓝 0)) ∧
      (1 < σ * Real.exp (-a) →
        ∀ k, ∃ L : ℕ → ℝ,
          (∀ j, ∀ᵐ ω ∂(ProbabilityTheory.cond (P j)
            (survivalSet κ (ℓ j) (X j))),
            Tendsto (fun n => classFreq κ (ℓ j) (wstar j) k (X j n ω))
              atTop (𝓝 (L j))) ∧
          Tendsto L atTop (𝓝 (quasispeciesLimit σ a k)))
    := by
  have _ := hℓpos
  have hex (j : ℕ) : ∃ E : PerronData σ (wstar j) (q j), E.r = 1 + (σ - 1) * E.x (wstar j) := by
    have : Nonempty (Genotype κ (ℓ j)) := ⟨wstar j⟩
    obtain ⟨r, x, y, hr1, -, hx, hy, hxs, hrx, hxe, hye⟩ :=
      exists_sharpPeak_eigenvectors hκ hσ (hqmem j) (wstar j)
    obtain ⟨u, -, hu⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
    exact ⟨⟨r, x, y, y u, hr1, hx, hy u, fun v => hu v (Finset.mem_univ v), hxs, hxe, hye⟩, hrx⟩
  choose E hEr using hex
  have hcond (j k : ℕ) : ∀ᵐ ω ∂(ProbabilityTheory.cond (P j) (survivalSet κ (ℓ j) (X j))),
      Tendsto (fun n => classFreq κ (ℓ j) (wstar j) k (X j n ω)) atTop
        (𝓝 (∑ v ∈ hammingClass κ (ℓ j) (wstar j) k, (E j).x v)) :=
    Measure.ae_smul_measure ((ae_restrict_iff'₀ (nullMeasurableSet_survival (hmodel j))).2
      (process_limit hκ hσ (hqmem j) (hmodel j) (E j) k)) _
  have hlim (k : ℕ) := tendsto_sharpPeak_eigenvector_classes hκ hσ ha hℓ hq hℓq hqmem wstar
    (r := fun j => (E j).r) (fun j => (E j).one_lt) (fun j => (E j).x) (fun j => (E j).x_pos)
    (fun j => (E j).x_sum) hEr (fun j => (E j).left) k
  refine ⟨fun j => survival_pos hκ hσ (hqmem j) (hmodel j) (E j), fun hle k => ?_,
    fun hgt k => ?_⟩
  · exact ⟨fun j => ∑ v ∈ hammingClass κ (ℓ j) (wstar j) k, (E j).x v, fun j => hcond j k,
      (hlim k).1 hle⟩
  · exact ⟨fun j => ∑ v ∈ hammingClass κ (ℓ j) (wstar j) k, (E j).x v, fun j => hcond j k,
      (hlim k).2 hgt⟩

end WantedExt.Biology.QuasispeciesSharpPeakWanted
