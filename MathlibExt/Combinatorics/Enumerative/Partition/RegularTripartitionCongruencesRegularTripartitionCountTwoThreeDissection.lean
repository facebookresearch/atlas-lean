/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruences
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitions
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesTwo

/-!
# 3-dissection of the 2-regular tripartition generating function

The three residue series satisfy denominator-cleared identities in integer power series.
The proof combines the psi and Euler-quotient dissections with a cubic norm of Euler products,
then separates the terms of the full series by the residue of their exponent modulo three
(`expand 3` components).

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Lemma 7, eqs. (10)–(12)
(`integers-2024-A86-lem-7`).
-/

open PowerSeries UpperHalfPlane Function Finset
open scoped PowerSeries.WithPiTopology

@[expose] public section

namespace MetaMathlibExt

private theorem tripartition_series_cube :
    PowerSeries.mk (fun n => (regularTripartitionCount 2 n : ℤ)) =
      lRegularPartitionSeries ℤ 2 ^ 3 := by
  ext n
  rw [coeff_mk, coeff_lRegularPartitionSeries_pow,
    regularTripartitionCount_eq_tripleRegularPartitionCount]
  rfl

private theorem tripartition_generating_series :
    qEulerProduct 1 ^ 3 * PowerSeries.mk (fun n => (regularTripartitionCount 2 n : ℤ)) =
      qEulerProduct 2 ^ 3 := by
  have hp : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + X ^ (i + 1))
      (lRegularPartitionSeries ℤ 2) := by
    have heq : lRegularPartitionSeries ℤ 2 =
        mk fun n => ((Nat.Partition.restricted n (¬ 2 ∣ ·)).card : ℤ) := by
      ext n
      rw [coeff_lRegularPartitionSeries, coeff_mk]
      rfl
    rw [heq]
    simpa only [Nat.Partition.card_restricted_eq_card_countRestricted _ (by decide : 0 < 2),
      Finset.sum_range_succ, Finset.sum_range_zero, mul_zero, mul_one, pow_zero, pow_one,
      zero_add] using Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ
        (m := 2) (by decide)
  have h := ((WithPiTopology.hasProd_one_sub_X_pow ℤ).mul hp).pow 3
  have hprod : qEulerProduct 1 ^ 3 * lRegularPartitionSeries ℤ 2 ^ 3 =
      qEulerProduct 2 ^ 3 := by
    rw [qEulerProduct_one, ← mul_pow]
    apply h.unique
    have h2 := (WithPiTopology.hasProd_one_sub_X_pow ℤ).map
      (expand 2 (by decide)) (by
        rw [continuous_iff_continuousAt]
        intro F
        rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
        intro n
        by_cases hn : 2 ∣ n
        · simpa [coeff_expand, hn] using
            (WithPiTopology.continuous_coeff ℤ (n / 2)).tendsto F
        · simp [coeff_expand, hn])
    rw [qEulerProduct_eq_expand 2 (by decide)]
    apply (h2.pow 3).congr_fun
    intro n
    simp only [Function.comp_def, map_sub, map_one, map_pow, expand_X]
    congr 1
    rw [← pow_mul, mul_comm 2 (n + 1), pow_mul]
    ring
  rw [tripartition_series_cube]
  exact hprod

private theorem coeff_shift_expand (F : ℤ⟦X⟧) (r s n : ℕ)
    (hr : r < 3) (hs : s < 3) :
    coeff (3 * n + r) (X ^ s * expand 3 (by decide) F) =
      if r = s then coeff n F else 0 := by
  rw [coeff_X_pow_mul']
  by_cases h : s ≤ 3 * n + r
  · simp only [h, ite_true, coeff_expand]
    by_cases hrs : r = s
    · subst s
      simp
    · have hn : ¬ 3 ∣ 3 * n + r - s := by omega
      simp [hn, hrs]
  · have hrs : r ≠ s := by omega
    simp [h, hrs]

private theorem tripartition_series_reconstruct :
    PowerSeries.mk (fun n => (regularTripartitionCount 2 n : ℤ)) =
      expand 3 (by decide) (mk fun n => (regularTripartitionCount 2 (3 * n) : ℤ)) +
        X * expand 3 (by decide) (mk fun n => (regularTripartitionCount 2 (3 * n + 1) : ℤ)) +
        X ^ 2 * expand 3 (by decide)
          (mk fun n => (regularTripartitionCount 2 (3 * n + 2) : ℤ)) := by
  ext n
  have hn : n = 3 * (n / 3) + n % 3 := by omega
  rw [hn, map_add, map_add]
  have he := coeff_shift_expand
  have h0 := he (mk fun n => (regularTripartitionCount 2 (3 * n) : ℤ)) (n % 3) 0
    (n / 3) (by omega) (by decide)
  have h1 := he (mk fun n => (regularTripartitionCount 2 (3 * n + 1) : ℤ)) (n % 3) 1
    (n / 3) (by omega) (by decide)
  have h2 := he (mk fun n => (regularTripartitionCount 2 (3 * n + 2) : ℤ)) (n % 3) 2
    (n / 3) (by omega) (by decide)
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  rw [h0, h1, h2]
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h <;>
    simp [h, coeff_mk]

private def HasExpansion (F : ℤ⟦X⟧) (f : ℂ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℕ => (F.coeff n : ℂ) * Periodic.qParam 1 (τ : ℂ) ^ n)
    (f (Periodic.qParam 1 (τ : ℂ)))

private theorem HasExpansion.mul {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : HasExpansion F f) (hg : HasExpansion G g) :
    HasExpansion (F * G) (fun q => f q * g q) := by
  intro τ
  let ι := Int.castRingHom ℂ
  simpa [← map_mul, coeff_map, ι] using
    ModularCurve.hasSum_qParam_mul 1 one_pos (map ι F) (map ι G)
      (fun z => f (Periodic.qParam 1 (z : ℂ))) (fun z => g (Periodic.qParam 1 (z : ℂ)))
      (by simpa [coeff_map, ι, HasExpansion] using hf)
      (by simpa [coeff_map, ι, HasExpansion] using hg) τ

private theorem HasExpansion.add {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : HasExpansion F f) (hg : HasExpansion G g) :
    HasExpansion (F + G) (fun q => f q + g q) := by
  intro τ
  simpa [map_add, Int.cast_add, add_mul] using (hf τ).add (hg τ)

private theorem HasExpansion.pow {F : ℤ⟦X⟧} {f : ℂ → ℂ}
    (hf : HasExpansion F f) (n : ℕ) : HasExpansion (F ^ n) (fun q => f q ^ n) := by
  induction n with
  | zero =>
    intro τ
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n => ?_
    by_cases hn : n = 0 <;> simp [coeff_one, hn]
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem euler_expansion (k : ℕ) (hk : k ≠ 0) :
    HasExpansion (qEulerProduct k) (fun q => eulerFunction (q ^ k)) := by
  rw [qEulerProduct_eq_expand k hk]
  intro τ
  have ht : ‖Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hkt : ‖Periodic.qParam 1 (τ : ℂ) ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht hk
  have inj : Function.Injective (k * ·) := mul_right_injective₀ hk
  apply (inj.hasSum_iff ?_).mp
  · refine (hasSum_eulerFunction_pentagonalSeries hkt).congr_fun fun n => ?_
    simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
    congr 1
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨m, rfl⟩ := hn
      simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hn]
  · intro n hn
    have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
    simp [coeff_expand_of_not_dvd _ _ _ hd]

private theorem X_expansion : HasExpansion (X : ℤ⟦X⟧) (fun q => q) := by
  intro τ
  refine (hasSum_ite_eq (1 : ℕ) (Periodic.qParam 1 (τ : ℂ))).congr_fun fun n => ?_
  by_cases hn : n = 1 <;> simp [coeff_X, hn]

private theorem expansion_unique {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : HasExpansion F f) (hg : HasExpansion G g)
    (heq : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → f q = g q) : F = G := by
  have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [cuspFunction, Pi.zero_comp, Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := hzero ▸ analyticAt_const
  let c (m : ℕ) : ℂ := (F.coeff m : ℂ) - G.coeff m
  have hh := hasFPowerSeriesOnBall_cuspFunction (c := c) one_pos han (fun τ => by
    have he := heq _ (Periodic.qParam_ne_zero _) (Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    simpa [c, smul_eq_mul, sub_mul, he] using (hf τ).sub (hg τ))
  rw [hzero] at hh
  have hz := hh.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.EventuallyEq.refl _ _)
  apply PowerSeries.ext
  intro n
  have hc := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := c) n).mp
    (congrFun hz n)
  simpa [c, sub_eq_zero] using hc

private theorem euler_nonzero {q : ℂ} (h : ‖q‖ < 1) : eulerFunction q ≠ 0 := by
  rw [eulerFunction_eq_tprod h]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n he
    have he' : q ^ (n + 1) = 1 := by linear_combination -he
    have hn := pow_lt_one₀ (norm_nonneg q) h (Nat.succ_ne_zero n)
    rwa [← norm_pow, he', norm_one, lt_self_iff_false] at hn
  · simpa [pow_succ, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) h).mul_right ‖q‖

private theorem psi_three_cleared :
    qEulerProduct 2 ^ 2 * qEulerProduct 3 * qEulerProduct 9 * qEulerProduct 18 =
      qEulerProduct 1 * (qEulerProduct 6 * qEulerProduct 9 ^ 3 +
        X * qEulerProduct 3 * qEulerProduct 18 ^ 3) := by
  have h1 := euler_expansion 1 (by decide)
  have h2 := euler_expansion 2 (by decide)
  have h3 := euler_expansion 3 (by decide)
  have h6 := euler_expansion 6 (by decide)
  have h9 := euler_expansion 9 (by decide)
  have h18 := euler_expansion 18 (by decide)
  apply expansion_unique ((((h2.pow 2).mul h3).mul h9).mul h18)
    (h1.mul ((h6.mul (h9.pow 3)).add ((X_expansion.mul h3).mul (h18.pow 3))))
  intro q hq0 hq
  have h := ramanujanPsi_three_dissection q hq
  have hdiag (k : ℕ) (hk : k ≠ 0) :
      QPochhammer.qPochhammerInfRaw (q ^ k) (q ^ k) = eulerFunction (q ^ k) := by
    rw [QPochhammer.qPochhammerInfRaw_eq_tprod,
      eulerFunction_eq_tprod (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hk)]
    exact tprod_congr fun n => by rw [pow_succ']
  have hdiag1 : QPochhammer.qPochhammerInfRaw q q = eulerFunction q := by
    simpa only [pow_one] using hdiag 1 (by decide)
  simp only [hdiag1, hdiag 2 (by decide), hdiag 3 (by decide),
    hdiag 6 (by decide), hdiag 9 (by decide), hdiag 18 (by decide)] at h
  have hn (k : ℕ) (hk : k ≠ 0) : eulerFunction (q ^ k) ≠ 0 :=
    euler_nonzero (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hk)
  have n1 := euler_nonzero hq
  have n3 := hn 3 (by decide)
  have n9 := hn 9 (by decide)
  have n18 := hn 18 (by decide)
  field_simp at h
  simp only [pow_one]
  linear_combination h

private noncomputable def normThree (z : ℂ) (F : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  ∏ i ∈ range 3, rescale (z ^ i) F

private noncomputable def eulerC (k : ℕ) : ℂ⟦X⟧ :=
  map (Int.castRingHom ℂ) (qEulerProduct k)

private theorem continuous_rescale (z : ℂ) :
    Continuous (rescale z : ℂ⟦X⟧ → ℂ⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro F
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  simpa only [coeff_rescale] using
    ((WithPiTopology.continuous_coeff ℂ n).tendsto F).const_mul (z ^ n)

private theorem eulerC_prod (d : ℕ) (hd : d ≠ 0) :
    HasProd (fun n : ℕ => (1 : ℂ⟦X⟧) - X ^ (d * (n + 1))) (eulerC d) := by
  have he := (WithPiTopology.hasProd_one_sub_X_pow ℂ).map
    (expand d hd) (by
      rw [continuous_iff_continuousAt]
      intro F
      rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
      intro n
      by_cases hn : d ∣ n
      · simpa [coeff_expand, hn] using
          (WithPiTopology.continuous_coeff ℂ (n / d)).tendsto F
      · simp [coeff_expand, hn])
  have hmap : map (Int.castRingHom ℂ) (pentagonalSeries ℤ) = pentagonalSeries ℂ := by
    ext n
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn
      simp [coeff_map, coeff_pentagonalSeries_pentagonal]
    · simp [coeff_map, coeff_pentagonalSeries_eq_zero _ hn]
  simpa [eulerC, qEulerProduct_eq_expand d hd, map_expand, hmap,
    Function.comp_def, ← pow_mul, mul_comm] using he

private theorem sparse_three_prod (d : ℕ) (hd : d ≠ 0) :
    HasProd (fun n : ℕ => if 3 ∣ n + 1 then (1 : ℂ⟦X⟧) - X ^ (d * (n + 1)) else 1)
      (eulerC (3 * d)) := by
  let g (k : ℕ) := 3 * k + 2
  have hg : Function.Injective g := by intro i j h; dsimp [g] at h; omega
  apply (hg.hasProd_iff ?_).mp
  · apply (eulerC_prod (3 * d) (by omega)).congr_fun
    intro k
    simp [g, show 3 * k + 2 + 1 = 3 * (k + 1) by omega, mul_left_comm, mul_assoc]
  · intro n hn
    have h : ¬ 3 ∣ n + 1 := by
      intro h
      exact hn ⟨n / 3, by dsimp [g]; omega⟩
    simp [h]

private theorem normThree_factor (z : ℂ) (hz : IsPrimitiveRoot z 3) (m : ℕ) :
    normThree z (1 - (X : ℂ⟦X⟧) ^ m) =
      if 3 ∣ m then (1 - X ^ m) ^ 3 else 1 - X ^ (3 * m) := by
  classical
  have htw (i : ℕ) : rescale (z ^ i) (1 - (X : ℂ⟦X⟧) ^ m) =
      1 - (C (z ^ m)) ^ i * X ^ m := by
    rw [map_sub, map_one, map_pow, rescale_X, mul_pow, ← C.map_pow, ← C.map_pow,
      ← pow_mul, ← pow_mul, Nat.mul_comm i m]
  simp only [normThree, htw]
  split_ifs with h
  · simp [(hz.pow_eq_one_iff_dvd m).mpr h]
  · have hcop := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h
    have hr := (hz.pow_of_coprime m hcop.symm).map_of_injective (C_injective (R := ℂ))
    have he := X_pow_sub_C_eq_prod hr (by decide) (rfl : (X ^ m : ℂ⟦X⟧) ^ 3 = _)
    simpa [Polynomial.eval_prod, ← pow_mul, Nat.mul_comm m 3] using
      (congrArg (Polynomial.eval 1) he).symm

private theorem normThree_euler (z : ℂ) (hz : IsPrimitiveRoot z 3) (d : ℕ)
    (hd : d ≠ 0) (hc : ¬ 3 ∣ d) :
    normThree z (eulerC d) * eulerC (9 * d) = eulerC (3 * d) ^ 4 := by
  have hn : HasProd (fun n : ℕ => normThree z (1 - (X : ℂ⟦X⟧) ^ (d * (n + 1))))
      (normThree z (eulerC d)) :=
    hasProd_prod fun i _ => (eulerC_prod d hd).map (rescale (z ^ i))
      (continuous_rescale _)
  have hl := hn.mul (sparse_three_prod (3 * d) (by omega))
  have hr := (eulerC_prod (3 * d) (by omega)).mul ((sparse_three_prod d hd).pow 3)
  simp only [show 3 * (3 * d) = 9 * d by omega] at hl
  rw [show (4 : ℕ) = 1 + 3 by decide, pow_add, pow_one]
  apply hl.unique (hr.congr_fun ?_)
  intro n
  simp only [normThree_factor z hz, (by decide : Nat.Prime 3).dvd_mul, or_iff_right hc]
  by_cases h : 3 ∣ n + 1 <;> simp [h, mul_assoc, mul_comm, mul_left_comm]

private theorem twist_euler_three (z : ℂ) (hz : z ^ 3 = 1) (k : ℕ) (hk : k ≠ 0) :
    rescale z (eulerC (3 * k)) = eulerC (3 * k) := by
  have he : eulerC (3 * k) = expand 3 (by decide) (eulerC k) := by
    unfold eulerC
    rw [← map_expand]
    exact congrArg (map (Int.castRingHom ℂ)) (expand_qEulerProduct 3 k (by decide) hk).symm
  rw [he]
  ext n
  rw [coeff_rescale, coeff_expand]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rw [pow_mul, hz, one_pow, one_mul]
  · rw [mul_zero]

private theorem normThree_add (z : ℂ) (hz : IsPrimitiveRoot z 3) (A B : ℂ⟦X⟧)
    (ha : ∀ i : ℕ, rescale (z ^ i) A = A)
    (hb : ∀ i : ℕ, rescale (z ^ i) B = C z ^ i * B) :
    normThree z (A + B) = A ^ 3 + B ^ 3 := by
  have hr := hz.map_of_injective (C_injective (R := ℂ))
  have he := X_pow_sub_C_eq_prod hr (by decide) (rfl : (-B) ^ 3 = _)
  have hp := congrArg (Polynomial.eval A) he
  have hneg : (-B) ^ 3 = -(B ^ 3) := by ring
  simpa [normThree, map_add, ha, hb, Polynomial.eval_prod, mul_neg, sub_neg_eq_add, hneg]
    using hp.symm

private theorem normThree_mul (z : ℂ) (A B : ℂ⟦X⟧) :
    normThree z (A * B) = normThree z A * normThree z B := by
  simp only [normThree, map_mul, prod_mul_distrib]

private theorem normThree_pow (z : ℂ) (A : ℂ⟦X⟧) (n : ℕ) :
    normThree z (A ^ n) = normThree z A ^ n := by
  simp only [normThree, map_pow, prod_pow]

private theorem normThree_phi_cleared :
    eulerC 3 ^ 8 * eulerC 6 ^ 3 * eulerC 9 * eulerC 18 ^ 4 =
      eulerC 6 ^ 4 * (eulerC 6 ^ 3 * eulerC 9 ^ 9 -
        8 * X ^ 3 * eulerC 3 ^ 3 * eulerC 18 ^ 9) := by
  let z := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hz : IsPrimitiveRoot z 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let A := eulerC 6 * eulerC 9 ^ 3
  let B := -2 * (X : ℂ⟦X⟧) * eulerC 3 * eulerC 18 ^ 3
  let D := eulerC 6 * eulerC 9 * eulerC 18
  have htw (k : ℕ) (hk : k ≠ 0) (i : ℕ) :
      rescale (z ^ i) (eulerC (3 * k)) = eulerC (3 * k) := by
    apply twist_euler_three _ _ k hk
    rw [← pow_mul, Nat.mul_comm i 3, pow_mul, hz.pow_eq_one, one_pow]
  have hA (i : ℕ) : rescale (z ^ i) A = A := by
    dsimp [A]
    simp only [map_mul, map_pow, htw 2 (by decide) i, htw 3 (by decide) i]
  have hD (i : ℕ) : rescale (z ^ i) D = D := by
    dsimp [D]
    simp only [map_mul, htw 2 (by decide) i, htw 3 (by decide) i, htw 6 (by decide) i]
  have hB (i : ℕ) : rescale (z ^ i) B = C z ^ i * B := by
    dsimp [B]
    simp only [map_mul, map_pow, map_neg, map_ofNat, rescale_X, C.map_pow,
      htw 1 (by decide) i, htw 6 (by decide) i]
    ring
  have hp : eulerC 1 ^ 2 * D = eulerC 2 * (A + B) := by
    have h := congrArg (map (Int.castRingHom ℂ)) qEulerProduct_sq_div_three_dissection
    simp only [map_mul, map_pow, map_sub, map_ofNat, map_X] at h
    change eulerC 1 ^ 2 * eulerC 6 * eulerC 9 * eulerC 18 =
      eulerC 2 * eulerC 6 * eulerC 9 ^ 3 -
        2 * X * eulerC 2 * eulerC 3 * eulerC 18 ^ 3 at h
    dsimp [A, B, D]
    linear_combination h
  have hn := congrArg (normThree z) hp
  simp only [normThree_mul, normThree_pow] at hn
  have hnd : normThree z D = D ^ 3 := by simp [normThree, hD]
  rw [hnd] at hn
  rw [normThree_add z hz A B hA hB] at hn
  have h1 := normThree_euler z hz 1 (by decide) (by decide)
  have h2 := normThree_euler z hz 2 (by decide) (by decide)
  norm_num only [mul_one] at h1
  have h9 : eulerC 9 ≠ 0 := by
    intro h
    have hc := congrArg (coeff 0) h
    simp only [eulerC, coeff_map, coeff_zero_eq_constantCoeff,
      constantCoeff_qEulerProduct (by decide : 1 ≤ 9), map_one, map_zero] at hc
    exact one_ne_zero hc
  apply mul_right_cancel₀ (pow_ne_zero 2 h9)
  dsimp [A, B, D] at hn
  linear_combination
    (eulerC 9 ^ 2 * eulerC 18) * hn +
    (eulerC 6 ^ 3 * eulerC 9 ^ 9 - 8 * X ^ 3 * eulerC 3 ^ 3 * eulerC 18 ^ 9) *
      eulerC 9 ^ 2 * h2 -
    (eulerC 6 ^ 3 * eulerC 9 ^ 3 * eulerC 18 ^ 4) *
      (normThree z (eulerC 1) * eulerC 9 + eulerC 3 ^ 4) * h1

private theorem phi_norm_integer :
    qEulerProduct 3 ^ 8 * qEulerProduct 6 ^ 3 * qEulerProduct 9 * qEulerProduct 18 ^ 4 =
      qEulerProduct 6 ^ 4 * (qEulerProduct 6 ^ 3 * qEulerProduct 9 ^ 9 -
        8 * X ^ 3 * qEulerProduct 3 ^ 3 * qEulerProduct 18 ^ 9) := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) (Int.cast_injective (α := ℂ))
  simpa only [map_mul, map_pow, map_sub, map_ofNat, map_X, eulerC] using normThree_phi_cleared

private theorem euler_ne_zero (k : ℕ) (hk : 1 ≤ k) : qEulerProduct k ≠ 0 := by
  intro h
  have hc := congrArg constantCoeff h
  rw [constantCoeff_qEulerProduct hk, map_zero] at hc
  exact one_ne_zero hc

private theorem full_tripartition_dissection :
    PowerSeries.mk (fun n => (regularTripartitionCount 2 n : ℤ)) *
        qEulerProduct 3 ^ 8 * qEulerProduct 9 * qEulerProduct 18 =
      qEulerProduct 3 ^ 7 * qEulerProduct 6 * qEulerProduct 9 * qEulerProduct 18 +
        3 * X * qEulerProduct 6 ^ 4 * qEulerProduct 9 ^ 6 +
        6 * X ^ 2 * qEulerProduct 3 * qEulerProduct 6 ^ 3 * qEulerProduct 9 ^ 3 *
          qEulerProduct 18 ^ 3 +
        12 * X ^ 3 * qEulerProduct 3 ^ 2 * qEulerProduct 6 ^ 2 * qEulerProduct 18 ^ 6 := by
  let S := PowerSeries.mk (fun n => (regularTripartitionCount 2 n : ℤ))
  let A := qEulerProduct 6 * qEulerProduct 9 ^ 3
  let B := X * qEulerProduct 3 * qEulerProduct 18 ^ 3
  have hphi : qEulerProduct 1 ^ 2 * qEulerProduct 6 * qEulerProduct 9 * qEulerProduct 18 =
      qEulerProduct 2 * (A - 2 * B) := by
    dsimp [A, B]
    linear_combination qEulerProduct_sq_div_three_dissection
  have hpsi : qEulerProduct 2 ^ 2 * qEulerProduct 3 * qEulerProduct 9 * qEulerProduct 18 =
      qEulerProduct 1 * (A + B) := psi_three_cleared
  have hr : S * qEulerProduct 3 * (A - 2 * B) = qEulerProduct 6 * (A + B) := by
    apply mul_left_cancel₀ (mul_ne_zero (euler_ne_zero 1 (by decide))
      (euler_ne_zero 2 (by decide)))
    linear_combination
      -(qEulerProduct 1 * S * qEulerProduct 3) * hphi +
      (qEulerProduct 2 * qEulerProduct 6) * hpsi +
      (qEulerProduct 3 * qEulerProduct 6 * qEulerProduct 9 * qEulerProduct 18) *
        tripartition_generating_series
  have hn : qEulerProduct 3 ^ 8 * qEulerProduct 9 * qEulerProduct 18 ^ 4 =
      qEulerProduct 6 * (A ^ 3 - 8 * B ^ 3) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (euler_ne_zero 6 (by decide)))
    dsimp [A, B]
    linear_combination phi_norm_integer
  apply mul_left_cancel₀ (mul_ne_zero (euler_ne_zero 3 (by decide))
    (pow_ne_zero 3 (euler_ne_zero 18 (by decide))))
  dsimp [S, A, B] at hr hn ⊢
  linear_combination
    qEulerProduct 6 * ((qEulerProduct 6 * qEulerProduct 9 ^ 3) ^ 2 +
      2 * (qEulerProduct 6 * qEulerProduct 9 ^ 3) *
        (X * qEulerProduct 3 * qEulerProduct 18 ^ 3) +
      4 * (X * qEulerProduct 3 * qEulerProduct 18 ^ 3) ^ 2) * hr +
    (PowerSeries.mk (fun n => (regularTripartitionCount 2 n : ℤ)) * qEulerProduct 3 -
      qEulerProduct 6) * hn

private theorem components_unique (A₀ A₁ A₂ B₀ B₁ B₂ : ℤ⟦X⟧)
    (h : expand 3 (by decide) A₀ + X * expand 3 (by decide) A₁ +
        X ^ 2 * expand 3 (by decide) A₂ =
      expand 3 (by decide) B₀ + X * expand 3 (by decide) B₁ +
        X ^ 2 * expand 3 (by decide) B₂) :
    A₀ = B₀ ∧ A₁ = B₁ ∧ A₂ = B₂ := by
  have h0 (F : ℤ⟦X⟧) (r n : ℕ) (hr : r < 3) :
      coeff (3 * n + r) (expand 3 (by decide) F) =
        if r = 0 then coeff n F else 0 := by
    simpa only [pow_zero, one_mul] using coeff_shift_expand F r 0 n hr (by decide)
  have hx (F : ℤ⟦X⟧) (r n : ℕ) (hr : r < 3) :
      coeff (3 * n + r) (X * expand 3 (by decide) F) =
        if r = 1 then coeff n F else 0 := by
    simpa only [pow_one] using coeff_shift_expand F r 1 n hr (by decide)
  have he (r n : ℕ) (hr : r < 3) :
      (if r = 0 then coeff n A₀ else 0) + (if r = 1 then coeff n A₁ else 0) +
        (if r = 2 then coeff n A₂ else 0) =
      (if r = 0 then coeff n B₀ else 0) + (if r = 1 then coeff n B₁ else 0) +
        (if r = 2 then coeff n B₂ else 0) := by
    have hc := congrArg (coeff (3 * n + r)) h
    simp only [map_add] at hc
    rw [h0 A₀ r n hr, hx A₁ r n hr, coeff_shift_expand A₂ r 2 n hr (by decide),
      h0 B₀ r n hr, hx B₁ r n hr, coeff_shift_expand B₂ r 2 n hr (by decide)] at hc
    exact hc
  refine ⟨PowerSeries.ext ?_, PowerSeries.ext ?_, PowerSeries.ext ?_⟩
  · intro n
    simpa using he 0 n (by decide)
  · intro n
    simpa using he 1 n (by decide)
  · intro n
    simpa using he 2 n (by decide)

local notation "𝔣" => qEulerProduct

/-- **The 3-dissection of the 2-regular tripartition generating function.** Let $T_2(n)$ be the
number of 2-regular tripartitions of $n$ and $f_k = \prod_{m \ge 1} (1 - q^{km})$. In the ring
$\mathbb{Z}[[q]]$ of integer power series,
$f_1^6 f_3 \sum_{n \ge 0} T_2(3n) q^n = f_1^5 f_2 f_3 + 12 q f_2^2 f_6^5$,
$f_1^8 f_6 \sum_{n \ge 0} T_2(3n + 1) q^n = 3 f_2^4 f_3^5$ and
$f_1^7 \sum_{n \ge 0} T_2(3n + 2) q^n = 6 f_2^3 f_3^2 f_6^2$.

Since each $f_k$ with $k \ge 1$ is invertible in $\mathbb{Z}[[q]]$, these say
$\sum_{n \ge 0} T_2(3n) q^n = f_2 / f_1 + 12 q f_2^2 f_6^5 / (f_1^6 f_3)$,
$\sum_{n \ge 0} T_2(3n + 1) q^n = 3 f_2^4 f_3^5 / (f_1^8 f_6)$ and
$\sum_{n \ge 0} T_2(3n + 2) q^n = 6 f_2^3 f_3^2 f_6^2 / f_1^7$.

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Lemma 7, eqs. (10)–(12)
(`integers-2024-A86-lem-7`). -/
public theorem regularTripartitionCount_two_three_dissection :
    𝔣 1 ^ 6 * 𝔣 3 * PowerSeries.mk (fun n => (regularTripartitionCount 2 (3 * n) : ℤ)) =
        𝔣 1 ^ 5 * 𝔣 2 * 𝔣 3 + 12 * X * 𝔣 2 ^ 2 * 𝔣 6 ^ 5 ∧
      𝔣 1 ^ 8 * 𝔣 6 * PowerSeries.mk (fun n => (regularTripartitionCount 2 (3 * n + 1) : ℤ)) =
        3 * 𝔣 2 ^ 4 * 𝔣 3 ^ 5 ∧
      𝔣 1 ^ 7 * PowerSeries.mk (fun n => (regularTripartitionCount 2 (3 * n + 2) : ℤ)) =
        6 * 𝔣 2 ^ 3 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2
    := by
  let S₀ : ℤ⟦X⟧ := mk fun n => (regularTripartitionCount 2 (3 * n) : ℤ)
  let S₁ : ℤ⟦X⟧ := mk fun n => (regularTripartitionCount 2 (3 * n + 1) : ℤ)
  let S₂ : ℤ⟦X⟧ := mk fun n => (regularTripartitionCount 2 (3 * n + 2) : ℤ)
  let D := 𝔣 1 ^ 8 * 𝔣 3 * 𝔣 6
  let A₀ := 𝔣 1 ^ 7 * 𝔣 2 * 𝔣 3 * 𝔣 6 + 12 * X * 𝔣 1 ^ 2 * 𝔣 2 ^ 2 * 𝔣 6 ^ 6
  let A₁ := 3 * 𝔣 2 ^ 4 * 𝔣 3 ^ 6
  let A₂ := 6 * 𝔣 1 * 𝔣 2 ^ 3 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3
  have hf := full_tripartition_dissection
  rw [tripartition_series_reconstruct] at hf
  have he1 := (expand_qEulerProduct 3 1 (by decide) (by decide)).symm
  have he2 := (expand_qEulerProduct 3 2 (by decide) (by decide)).symm
  have he3 := (expand_qEulerProduct 3 3 (by decide) (by decide)).symm
  have he6 := (expand_qEulerProduct 3 6 (by decide) (by decide)).symm
  norm_num only [mul_one] at he1
  have h : expand 3 (by decide) (D * S₀) + X * expand 3 (by decide) (D * S₁) +
      X ^ 2 * expand 3 (by decide) (D * S₂) =
      expand 3 (by decide) A₀ + X * expand 3 (by decide) A₁ +
        X ^ 2 * expand 3 (by decide) A₂ := by
    dsimp [D, A₀, A₁, A₂, S₀, S₁, S₂]
    simp only [map_mul, map_add, map_pow, map_ofNat, expand_X]
    rw [← he1, ← he2, ← he3, ← he6]
    linear_combination hf
  obtain ⟨h₀, h₁, h₂⟩ := components_unique _ _ _ _ _ _ h
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (euler_ne_zero 1 (by decide)))
      (euler_ne_zero 6 (by decide)))
    dsimp [D, A₀, S₀] at h₀
    linear_combination h₀
  · apply mul_left_cancel₀ (euler_ne_zero 3 (by decide))
    dsimp [D, A₁, S₁] at h₁
    linear_combination h₁
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (euler_ne_zero 1 (by decide))
      (euler_ne_zero 3 (by decide))) (euler_ne_zero 6 (by decide)))
    dsimp [D, A₂, S₂] at h₂
    linear_combination h₂

end MetaMathlibExt

end
