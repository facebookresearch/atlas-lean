/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.BoundedUniversalHashing
public import CSLibExt.Security.QuantitativeInformationFlow
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Analysis.Real.Sqrt

import CSLibExt.Crypto.RandomnessExtraction.LeftoverHash
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Leftover hash lemma

`Cslib.Crypto.LeftoverHash.leftoverHash` bounds the statistical distance of independent sources
hashed with a shared uniform key. The proof bounds the average collision probability for one
source, applies Cauchy–Schwarz, and uses a finite product hybrid argument.

## Main results

- `Cslib.Crypto.LeftoverHash.leftoverHash`: the bound for a bounded universal hash family,
  sources with bounded prior vulnerability, and their product joint law.

D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 8.10.4, Theorem 8.11 (numbered the same in version 0.4, 2017, Section 8.10.4).
-/

@[expose] public section

namespace Cslib.Crypto.LeftoverHash

open Cslib.Crypto.BoundedUniversalHashing
open Cslib.Security.QuantitativeInformationFlow
open scoped Cslib.Probability.PMF

private theorem total_real {S : Type*} [Fintype S] (p : PMF S) :
    ∑ x, (p x).toReal = 1 := by
  have h := congrArg ENNReal.toReal p.tsum_coe
  simpa only [tsum_fintype, ENNReal.toReal_sum (fun x _ => p.apply_ne_top x),
    ENNReal.toReal_one] using h

open scoped Classical in
private theorem map_mass {S T : Type*} [Fintype S] (p : PMF S) (f : S → T) (t : T) :
    (p.map f t).toReal = ∑ s, if f s = t then (p s).toReal else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro s _
    split <;> simp_all [eq_comm]
  · intro s _
    split <;> simp_all [p.apply_ne_top]

open scoped Classical in
private theorem map_collision {K S T : Type*} [Fintype S] [Fintype T]
    (H : K → S → T) (p : PMF S) (k : K) :
    ∑ t, (p.map (H k) t).toReal ^ 2 =
      ∑ x, ∑ y, if H k x = H k y then (p x).toReal * (p y).toReal else 0 := by
  classical
  simp_rw [map_mass, pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp [ite_mul, mul_ite, eq_comm]

private theorem collision_sum_bound {K S T : Type*} [Fintype K] [Nonempty K]
    [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    (H : K → S → T) (α γ : ℝ)
    (hH : IsBoundedUniversal H ((1 + α) / Fintype.card T)) (p : PMF S)
    (hp : vulnerability p ≤ γ) :
    ∑ k, ∑ t, (p.map (H k) t).toReal ^ 2 ≤
      (Fintype.card K : ℝ) * (γ + (1 + α) / Fintype.card T) := by
  classical
  have hsum := total_real p
  have hK : 0 < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : ∀ x y, (∑ k, if H k x = H k y then (1 : ℝ) else 0) ≤
      (Fintype.card K : ℝ) * ((1 + α) / Fintype.card T + if x = y then 1 else 0) := by
    intro x y
    by_cases hxy : x = y
    · subst y
      simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      nlinarith [hH.2.1]
    · have hb := (div_le_iff₀ hK).mp (hH.2.2 x y hxy)
      simpa [collisionProbability, hxy, Finset.sum_boole, mul_comm] using hb
  calc
    _ = ∑ x, ∑ y, (p x).toReal * (p y).toReal *
        (∑ k, if H k x = H k y then (1 : ℝ) else 0) := by
      simp_rw [map_collision]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      split <;> simp_all
    _ ≤ ∑ x, ∑ y, (p x).toReal * (p y).toReal *
        ((Fintype.card K : ℝ) * ((1 + α) / Fintype.card T + if x = y then 1 else 0)) := by
      gcongr with x _ y _
      exact hc x y
    _ = (Fintype.card K : ℝ) *
        ((1 + α) / Fintype.card T + ∑ x, (p x).toReal ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      simp [← Finset.mul_sum, hsum,
        mul_assoc, mul_comm, mul_ite, ite_mul, pow_two]
    _ ≤ _ := by
      simpa [add_comm] using mul_le_mul_of_nonneg_left
        (add_le_add_left ((sum_toReal_sq_le_vulnerability p).trans hp) _)
        (le_of_lt hK)

private theorem single_source {K S T : Type*} [Fintype K] [Nonempty K]
    [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    (H : K → S → T) (α γ : ℝ)
    (hH : IsBoundedUniversal H ((1 + α) / Fintype.card T)) (p : PMF S)
    (hp : vulnerability p ≤ γ) :
    ∑ k, ∑ t, |(p.map (H k) t).toReal - (Fintype.card T : ℝ)⁻¹| ≤
      (Fintype.card K : ℝ) * Real.sqrt (Fintype.card T * γ + α) := by
  have hK : 0 < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hT : 0 < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hv : (∑ k, ∑ t, ((p.map (H k) t).toReal - (Fintype.card T : ℝ)⁻¹) ^ 2) =
      (∑ k, ∑ t, (p.map (H k) t).toReal ^ 2) -
        (Fintype.card K : ℝ) / Fintype.card T := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, total_real,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
    ring
  have hc := collision_sum_bound H α γ hH p hp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (K × T))
    (fun _ => (1 : ℝ))
    (fun kt => |(p.map (H kt.1) kt.2).toReal - (Fintype.card T : ℝ)⁻¹|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Fintype.card_prod, Nat.cast_mul, sq_abs,
    Fintype.sum_prod_type] at hcs
  rw [hv] at hcs
  have hs : (∑ k, ∑ t, |(p.map (H k) t).toReal - (Fintype.card T : ℝ)⁻¹|) ^ 2 ≤
      (Fintype.card K : ℝ) ^ 2 * (Fintype.card T * γ + α) := by
    have he : (Fintype.card K : ℝ) * Fintype.card T *
        ((Fintype.card K : ℝ) * (γ + (1 + α) / Fintype.card T) -
          (Fintype.card K : ℝ) / Fintype.card T) =
        (Fintype.card K : ℝ) ^ 2 * (Fintype.card T * γ + α) := by
      field_simp
      ring
    rw [← he]
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hc _) (le_of_lt (mul_pos hK hT)))
  have hD : 0 ≤ Fintype.card T * γ + α := by
    exact nonneg_of_mul_nonneg_right
      ((sq_nonneg _).trans hs) (sq_pos_of_pos hK)
  have he : ((Fintype.card K : ℝ) * Real.sqrt (Fintype.card T * γ + α)) ^ 2 =
      (Fintype.card K : ℝ) ^ 2 * (Fintype.card T * γ + α) := by
    rw [mul_pow, Real.sq_sqrt hD]
  rw [← he] at hs
  exact (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
    (mul_nonneg hK.le (Real.sqrt_nonneg _))).mp hs

open scoped Classical in
private theorem product_change {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (p : I → PMF T) (q : PMF T) (i : I) :
    ∑ t : I → T, |(∏ j, (Function.update p i q j (t j)).toReal) -
      ∏ j, (p j (t j)).toReal| = ∑ x, |(q x).toReal - (p i x).toReal| := by
  classical
  have hu (t : I → T) : (fun j => (Function.update p i q j (t j)).toReal) =
      Function.update (fun j => (p j (t j)).toReal) i (q (t i)).toReal := by
    ext j
    by_cases h : j = i <;> simp [h]
  have he (t : I → T) :
      |(∏ j, (Function.update p i q j (t j)).toReal) - ∏ j, (p j (t j)).toReal| =
        ∏ j, if j = i then |(q (t j)).toReal - (p j (t j)).toReal|
          else (p j (t j)).toReal := by
    rw [hu, Finset.prod_update_of_mem (Finset.mem_univ i)]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton (s := Finset.univ) i
      (fun j => (p j (t j)).toReal) (by simp)]
    rw [← sub_mul, abs_mul, abs_of_nonneg
      (Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg))]
    rw [← Finset.prod_update_of_mem (Finset.mem_univ i)]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : j = i <;> simp [h]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun j x =>
    if j = i then |(q x).toReal - (p j x).toReal| else (p j x).toReal)]
  have hn (j : I) := total_real (p j)
  simp only [Finset.sum_ite_irrel, hn]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

open scoped Classical in
private theorem product_l1 {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (p q : I → PMF T) :
    ∑ t : I → T, |(∏ j, (p j (t j)).toReal) - ∏ j, (q j (t j)).toReal| ≤
      ∑ i, ∑ x, |(p i x).toReal - (q i x).toReal| := by
  classical
  have h (s : Finset I) :
      ∑ t : I → T, |(∏ j, ((if j ∈ s then p j else q j) (t j)).toReal) -
        ∏ j, (q j (t j)).toReal| ≤
        ∑ i ∈ s, ∑ x, |(p i x).toReal - (q i x).toReal| := by
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      have he : (fun j => if j ∈ insert i s then p j else q j) =
          Function.update (fun j => if j ∈ s then p j else q j) i (p i) := by
        ext j
        by_cases hji : j = i <;> simp [hji]
      simp_rw [congrFun he]
      rw [Finset.sum_insert hi]
      calc
        _ ≤ (∑ t : I → T, |(∏ j, (Function.update
            (fun j => if j ∈ s then p j else q j) i (p i) j (t j)).toReal) -
            ∏ j, ((if j ∈ s then p j else q j) (t j)).toReal|) +
            ∑ t : I → T, |(∏ j, ((if j ∈ s then p j else q j) (t j)).toReal) -
              ∏ j, (q j (t j)).toReal| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun _ _ => abs_sub_le _ _ _)
        _ ≤ _ := by
          rw [product_change]
          simpa [hi] using add_le_add_left ih
            (∑ x, |(p i x).toReal - (q i x).toReal|)
  simpa using h Finset.univ

open scoped Classical in
private theorem map_product {I S T : Type*} [Fintype I] [Finite S]
    (μ : I → PMF S) (ν : PMF (I → S))
    (hν : ∀ s, ν s = ∏ i, μ i (s i)) (f : I → S → T) (t : I → T) :
    ν.map (fun s i => f i (s i)) t = ∏ i, (μ i).map (f i) (t i) := by
  classical
  let _ := Fintype.ofFinite S
  simp only [PMF.map_apply, tsum_fintype]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [hν]
  by_cases h : t = fun i => f i (s i)
  · subst t
    simp
  · have hi : ∃ i, t i ≠ f i (s i) := by
      simpa only [funext_iff, not_forall] using h
    obtain ⟨i, hi⟩ := hi
    rw [ite_eq_right h]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem keyed_apply {K S T : Type*} [Fintype K] [Nonempty K]
    (ν : PMF S) (f : K → S → T) (k : K) (t : T) :
    ((Cslib.Probability.PMF.uniformOfFintype K).bind
      fun k => ν.map fun s => (k, f k s)) (k, t) =
      (Cslib.Probability.PMF.uniformOfFintype K k) * (ν.map (f k) t) := by
  have he (k : K) : ν.map (fun s => (k, f k s)) =
      (ν.map (f k)).map (fun t => (k, t)) := by
    rw [PMF.map_comp]
    rfl
  simp_rw [he]
  exact Cslib.Probability.PMF.bind_pair_apply _ _ _ _

private theorem keyed_distance {K S T : Type*} [Fintype K] [Nonempty K]
    [Finite S] [Fintype T] [Nonempty T] (H : K → S → T) {m : ℕ}
    (μ : Fin m → PMF S) (ν : PMF (Fin m → S))
    (hν : ∀ s, ν s = ∏ i, μ i (s i)) :
    dist ((Cslib.Probability.PMF.uniformOfFintype K).bind fun k =>
        ν.map fun s => (k, fun i => H k (s i)))
      (Cslib.Probability.PMF.uniformOfFintype (K × (Fin m → T))) =
        (∑ k, ∑ t : Fin m → T, |(∏ i, ((μ i).map (H k) (t i)).toReal) -
          ∏ i, (Cslib.Probability.PMF.uniformOfFintype T (t i)).toReal|) / Fintype.card K / 2 := by
  classical
  let u := Cslib.Probability.PMF.uniformOfFintype T
  have hK : 0 < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp (k : K) (t : Fin m → T) :
      (((Cslib.Probability.PMF.uniformOfFintype K).bind fun k =>
        ν.map fun s => (k, fun i => H k (s i))) (k, t)).toReal =
        (Fintype.card K : ℝ)⁻¹ * ∏ i, ((μ i).map (H k) (t i)).toReal := by
    rw [keyed_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
      map_product μ ν hν (fun _ => H k)]
    simp [ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_inv]
  have hu (k : K) (t : Fin m → T) :
      (Cslib.Probability.PMF.uniformOfFintype (K × (Fin m → T)) (k, t)).toReal =
        (Fintype.card K : ℝ)⁻¹ * ∏ i, (u (t i)).toReal := by
    simp [u, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
      ENNReal.toReal_inv, mul_inv_rev, mul_comm]
  rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_prod_type]
  simp_rw [hp, hu, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hK.le)]
  simp only [← Finset.mul_sum]
  ring

/-- **Leftover hash lemma.** Let $H$ be a keyed hash function over finite sets $(K, S, T)$ that
is a $(1 + \alpha)/N$-UHF, where $N = |T|$. Let $k, s_1, \dots, s_m$ be mutually independent
random variables, where $k$ is uniformly distributed over $K$ and each $s_i$ has law $\mu_i$ with
guessing probability at most $\gamma$. Then the statistical distance between
$(k, H(k, s_1), \dots, H(k, s_m))$ and the uniform distribution on $K \times T^m$ is at most
$\frac{m}{2}\sqrt{N\gamma + \alpha}$.

The joint law of $(s_1, \dots, s_m)$ is a law $\nu$ on $S^m$ whose masses are the products of
those of $\mu_1, \dots, \mu_m$, and $k$ is drawn independently of it.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
Theorem 8.11. -/
public theorem leftoverHash {K S T : Type*} [Fintype K] [Nonempty K] [Fintype S] [Nonempty S]
    [Fintype T] [Nonempty T] (H : K → S → T) (α γ : ℝ)
    (hH : IsBoundedUniversal H ((1 + α) / Fintype.card T)) {m : ℕ} (μ : Fin m → PMF S)
    (hγ : ∀ i, vulnerability (μ i) ≤ γ) (ν : PMF (Fin m → S))
    (hν : ∀ s, ν s = ∏ i, μ i (s i)) :
    dist ((Cslib.Probability.PMF.uniformOfFintype K).bind fun k =>
        ν.map fun s => (k, fun i => H k (s i)))
      (Cslib.Probability.PMF.uniformOfFintype (K × (Fin m → T))) ≤
      (m : ℝ) / 2 * Real.sqrt (Fintype.card T * γ + α) := by
  classical
  let u := Cslib.Probability.PMF.uniformOfFintype T
  have hK : 0 < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [keyed_distance H μ ν hν]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (div_le_iff₀ hK).mpr
  calc
    _ ≤ ∑ k, ∑ i, ∑ t, |((μ i).map (H k) t).toReal - (u t).toReal| :=
      Finset.sum_le_sum (fun k _ => product_l1 (fun i => (μ i).map (H k)) (fun _ => u))
    _ = ∑ i, ∑ k, ∑ t, |((μ i).map (H k) t).toReal -
        (Fintype.card T : ℝ)⁻¹| := by
      rw [Finset.sum_comm]
      simp only [u, Cslib.Probability.PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    _ ≤ ∑ _i : Fin m, (Fintype.card K : ℝ) *
        Real.sqrt (Fintype.card T * γ + α) :=
      Finset.sum_le_sum (fun i _ => single_source H α γ hH (μ i) (hγ i))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end Cslib.Crypto.LeftoverHash

end
