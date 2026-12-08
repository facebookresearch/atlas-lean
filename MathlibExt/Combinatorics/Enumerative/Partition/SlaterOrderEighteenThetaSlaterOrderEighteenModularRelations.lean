/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
import MathlibExt.Combinatorics.Enumerative.Partition.SlaterOrderEighteenThetaRamanujanThetaEtaQuotients
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanSummability


/-!
# Modular relations for the order-eighteen Rogers-Ramanujan-Slater functions

This module proves the seven modular relations for complex `q` satisfying
`‖q‖ < 1` and `q ≠ 0`. The proof reindexes absolutely summable double theta
series into nine lattice classes and uses Ramanujan's eta-quotient identities.

Source: A. Vanitha, M. P. Chaudhary, and Madiha Khanum, *Modular Relations for the
Rogers-Ramanujan-Slater Type Functions of Order Eighteen with Applications to Partitions*,
INTEGERS 24 (2024), Article A103, Theorem 1, Equations (12)-(18).
-/

namespace MetaMathlibExt

@[expose] public section

open QPochhammer

private lemma thetaTerm_eq {q : ℂ} (hq0 : q ≠ 0) (k : ℕ) (l e n : ℤ) :
    ramanujanThetaTerm ((-1 : ℂ) ^ e * q ^ ((k : ℤ) + l))
        ((-1 : ℂ) ^ e * q ^ ((k : ℤ) - l)) n =
      (-1 : ℂ) ^ (e * n) * q ^ ((k : ℤ) * n * n + l * n) := by
  let u := (n * (n + 1) / 2).toNat
  let v := (n * (n - 1) / 2).toNat
  have hu : 2 * (u : ℤ) = n * (n + 1) := by
    have hn : 0 ≤ n * (n + 1) := by
      rcases le_or_gt 0 n with h | h
      · exact mul_nonneg h (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg hn (by decide)), mul_comm]
    exact Int.ediv_mul_cancel (Int.even_mul_succ_self n).two_dvd
  have hv : 2 * (v : ℤ) = n * (n - 1) := by
    have hn : 0 ≤ n * (n - 1) := by
      rcases le_or_gt 1 n with h | h
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg hn (by decide)), mul_comm]
    exact Int.ediv_mul_cancel (Int.even_mul_pred_self n).two_dvd
  have huv : (u : ℤ) = n + v := by linarith only [hu, hv]
  have hs : (-1 : ℂ) ^ (e * ((u + v : ℕ) : ℤ)) = (-1 : ℂ) ^ (e * n) := by
    rw [Nat.cast_add, huv, add_assoc, ← two_mul, mul_add,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    rw [show e * (2 * (v : ℤ)) = 2 * (e * v) by ring,
      zpow_mul (-1 : ℂ) 2 (e * v)]
    norm_num
  have he : ((k : ℤ) + l) * u + ((k : ℤ) - l) * v = (k : ℤ) * n * n + l * n := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    linear_combination ((k : ℤ) + l) * hu + ((k : ℤ) - l) * hv
  change ((-1 : ℂ) ^ e * q ^ ((k : ℤ) + l)) ^ u *
    ((-1 : ℂ) ^ e * q ^ ((k : ℤ) - l)) ^ v = _
  rw [mul_pow, mul_pow]
  simp only [← zpow_natCast (n := u), ← zpow_natCast (n := v), ← zpow_mul]
  rw [← mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    ← mul_add, ← Nat.cast_add, hs, ← zpow_add₀ hq0, he]

private noncomputable def thetaSeries (q : ℂ) (k : ℕ) (l e : ℤ) : ℂ :=
  ramanujanThetaRaw ((-1 : ℂ) ^ e * q ^ ((k : ℤ) + l))
    ((-1 : ℂ) ^ e * q ^ ((k : ℤ) - l))

private lemma series_summable {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (k : ℕ) (hk : 0 < k) (l e : ℤ) :
    Summable (fun n : ℤ => ‖(-1 : ℂ) ^ (e * n) * q ^ ((k : ℤ) * n * n + l * n)‖) := by
  have hp : ((-1 : ℂ) ^ e * q ^ ((k : ℤ) + l)) *
      ((-1 : ℂ) ^ e * q ^ ((k : ℤ) - l)) = q ^ (2 * k) := by
    rw [← mul_mul_mul_comm, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      ← two_mul, zpow_mul]
    norm_num
    rw [← zpow_add₀ hq0]
    rw [show (k : ℤ) + l + ((k : ℤ) - l) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have ht : ‖((-1 : ℂ) ^ e * q ^ ((k : ℤ) + l)) *
      ((-1 : ℂ) ^ e * q ^ ((k : ℤ) - l))‖ < 1 := by
    rw [hp, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  simpa only [thetaTerm_eq hq0] using ramanujanTheta_summable
    ((-1 : ℂ) ^ e * q ^ ((k : ℤ) + l))
    ((-1 : ℂ) ^ e * q ^ ((k : ℤ) - l)) ht

private lemma series_eq {q : ℂ} (hq0 : q ≠ 0) (k : ℕ) (l e : ℤ) :
    thetaSeries q k l e = ∑' n : ℤ,
      (-1 : ℂ) ^ (e * n) * q ^ ((k : ℤ) * n * n + l * n) := by
  simp only [thetaSeries, ramanujanThetaRaw, thetaTerm_eq hq0]

private def residueEquiv : Fin 9 × ℤ ≃ ℤ where
  toFun := fun (r, u) => 9 * u + r.val - 4
  invFun := fun z => (⟨((z + 4) % 9).toNat, by omega⟩, (z + 4) / 9)
  left_inv := by
    rintro ⟨r, u⟩
    apply Prod.ext
    · apply Fin.ext
      dsimp
      omega
    · dsimp
      omega
  right_inv := by
    intro z
    dsimp
    omega

private def shearEquiv (b : ℤ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun := fun (i, j) => (i + b * j, j)
  invFun := fun (i, j) => (i - b * j, j)
  left_inv := by rintro ⟨i, j⟩; dsimp; congr 1; ring
  right_inv := by rintro ⟨i, j⟩; dsimp; congr 1; ring

private def differenceEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun := fun (u, v) => (u, u - v)
  invFun := fun (u, v) => (u, u - v)
  left_inv := by rintro ⟨u, v⟩; dsimp; congr 1; ring
  right_inv := by rintro ⟨u, v⟩; dsimp; congr 1; ring

private def latticeEquiv (b : ℤ) : Fin 9 × (ℤ × ℤ) ≃ ℤ × ℤ :=
  (Equiv.prodCongr (Equiv.refl _) differenceEquiv).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr residueEquiv (Equiv.refl _)).trans (shearEquiv b).symm))

private lemma latticeEquiv_apply (a b : ℕ) (hab : a + b = 9) (r : Fin 9) (u v : ℤ) :
    latticeEquiv b (r, (u, v)) =
      ((a : ℤ) * u + b * v + ((r.val : ℤ) - 4), u - v) := by
  have hab' : (a : ℤ) + b = 9 := by exact_mod_cast hab
  change (9 * u + r.val - 4 - b * (u - v), u - v) = _
  congr 1
  linear_combination -u * hab'

private lemma series_product_split {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 9) :
    thetaSeries q 1 0 0 * thetaSeries q (a * b) 0 1 =
      ∑ r : Fin 9, q ^ (((r.val : ℤ) - 4) ^ 2) *
        thetaSeries q (9 * a) (2 * a * ((r.val : ℤ) - 4)) 1 *
        thetaSeries q (9 * b) (2 * b * ((r.val : ℤ) - 4)) 1 := by
  let W := fun (k : ℕ) (l e n : ℤ) =>
    (-1 : ℂ) ^ (e * n) * q ^ ((k : ℤ) * n * n + l * n)
  have hleft : Summable (fun p : ℤ × ℤ => W 1 0 0 p.1 * W (a * b) 0 1 p.2) :=
    summable_mul_of_summable_norm (series_summable hq hq0 1 (by decide) 0 0)
      (series_summable hq hq0 (a * b) (Nat.mul_pos ha hb) 0 1)
  rw [series_eq hq0, series_eq hq0,
    tsum_mul_tsum_of_summable_norm (series_summable hq hq0 1 (by decide) 0 0)
      (series_summable hq hq0 (a * b) (Nat.mul_pos ha hb) 0 1)]
  change (∑' p : ℤ × ℤ, W 1 0 0 p.1 * W (a * b) 0 1 p.2) = _
  rw [← (latticeEquiv b).tsum_eq]
  have htrans := (latticeEquiv b).summable_iff.mpr hleft
  change Summable (fun p : Fin 9 × (ℤ × ℤ) =>
    W 1 0 0 ((latticeEquiv b) p).1 * W (a * b) 0 1 ((latticeEquiv b) p).2) at htrans
  rw [htrans.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro r _
  have hab' : (a : ℤ) + b = 9 := by exact_mod_cast hab
  have ht (u v : ℤ) :
      W 1 0 0 (a * u + b * v + ((r.val : ℤ) - 4)) * W (a * b) 0 1 (u - v) =
        q ^ (((r.val : ℤ) - 4) ^ 2) *
          (W (9 * a) (2 * a * ((r.val : ℤ) - 4)) 1 u *
            W (9 * b) (2 * b * ((r.val : ℤ) - 4)) 1 v) := by
    have hs : (-1 : ℂ) ^ (u - v) = (-1 : ℂ) ^ u * (-1 : ℂ) ^ v := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), div_eq_mul_inv,
        ← inv_zpow, inv_neg, inv_one]
    simp only [W, zero_mul, one_mul, add_zero, zpow_zero]
    rw [hs]
    have he : (a * u + b * v + ((r.val : ℤ) - 4)) ^ 2 +
          ((a * b : ℕ) : ℤ) * (u - v) * (u - v) =
        ((r.val : ℤ) - 4) ^ 2 +
          (((9 * a : ℕ) : ℤ) * u * u + 2 * a * ((r.val : ℤ) - 4) * u) +
          (((9 * b : ℕ) : ℤ) * v * v + 2 * b * ((r.val : ℤ) - 4) * v) := by
      push_cast
      linear_combination ((a : ℤ) * u * u + b * v * v) * hab'
    calc
      _ = ((-1 : ℂ) ^ u * (-1 : ℂ) ^ v) *
          q ^ ((a * u + b * v + ((r.val : ℤ) - 4)) ^ 2 +
            ((a * b : ℕ) : ℤ) * (u - v) * (u - v)) := by
        rw [zpow_add₀ hq0]
        ring
      _ = _ := by
        rw [he, zpow_add₀ hq0, zpow_add₀ hq0]
        ring
  simp_rw [latticeEquiv_apply a b hab, ht, tsum_mul_left, series_eq hq0]
  rw [← tsum_mul_tsum_of_summable_norm
    (series_summable hq hq0 (9 * a) (by omega) _ 1)
    (series_summable hq hq0 (9 * b) (by omega) _ 1)]
  simp only [mul_assoc]

private lemma series_neg (q : ℂ) (k : ℕ) (l e : ℤ) :
    thetaSeries q k (-l) e = thetaSeries q k l e := by
  dsimp only [thetaSeries]
  rw [show (k : ℤ) + -l = (k : ℤ) - l by ring,
    show (k : ℤ) - -l = (k : ℤ) + l by ring]
  exact ramanujanThetaRaw_symm _ _

private lemma series_nine {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 9) :
    let T := fun r : ℤ => thetaSeries q (9 * a) (2 * a * r) 1 *
      thetaSeries q (9 * b) (2 * b * r) 1
    thetaSeries q 1 0 0 * thetaSeries q (a * b) 0 1 =
      T 0 + 2 * q * T 1 + 2 * q ^ 4 * T 2 + 2 * q ^ 9 * T 3 + 2 * q ^ 16 * T 4 := by
  dsimp only
  let T := fun r : ℤ => thetaSeries q (9 * a) (2 * a * r) 1 *
    thetaSeries q (9 * b) (2 * b * r) 1
  have hs (r : ℤ) : T (-r) = T r := by
    dsimp only [T]
    rw [mul_neg, mul_neg, series_neg, series_neg]
  have h : thetaSeries q 1 0 0 * thetaSeries q (a * b) 0 1 =
      ∑ r : Fin 9, q ^ (((r.val : ℤ) - 4) ^ 2) * T ((r.val : ℤ) - 4) := by
    simpa only [T, mul_assoc] using series_product_split hq hq0 a b ha hb hab
  norm_num [Fin.sum_univ_succ] at h
  rw [hs 4, hs 3, hs 2, hs 1] at h
  change _ = T 0 + 2 * q * T 1 + 2 * q ^ 4 * T 2 + 2 * q ^ 9 * T 3 + 2 * q ^ 16 * T 4
  linear_combination h

private lemma series_order_eighteen (q : ℂ) (n t : ℕ) (ht : t ≤ 4) :
    thetaSeries q (9 * n) (2 * n * t) 1 =
      ramanujanThetaRaw (-(q ^ n) ^ (9 + 2 * t)) (-(q ^ n) ^ (9 - 2 * t)) := by
  dsimp only [thetaSeries]
  simp only [zpow_one, neg_one_mul]
  congr 1 <;> congr 1 <;> rw [← pow_mul, ← zpow_natCast] <;> congr 1
  · push_cast
    ring
  · rw [Nat.cast_mul n (9 - 2 * t), Nat.cast_sub (show 2 * t ≤ 9 by omega)]
    push_cast
    ring

private lemma series_shift {q : ℂ} (hq0 : q ≠ 0) (k : ℕ) (l e s : ℤ) :
    thetaSeries q k l e = (-1 : ℂ) ^ (e * s) * q ^ ((k : ℤ) * s * s + l * s) *
      thetaSeries q k (l + 2 * k * s) e := by
  simp_rw [series_eq hq0]
  rw [← (Equiv.addRight s).tsum_eq]
  simp only [Equiv.coe_addRight]
  have ht (n : ℤ) :
      (-1 : ℂ) ^ (e * (n + s)) * q ^ ((k : ℤ) * (n + s) * (n + s) + l * (n + s)) =
        ((-1 : ℂ) ^ (e * s) * q ^ ((k : ℤ) * s * s + l * s)) *
          ((-1 : ℂ) ^ (e * n) * q ^ ((k : ℤ) * n * n + (l + 2 * k * s) * n)) := by
    rw [show e * (n + s) = e * s + e * n by ring,
      show (k : ℤ) * (n + s) * (n + s) + l * (n + s) =
        ((k : ℤ) * s * s + l * s) + ((k : ℤ) * n * n + (l + 2 * k * s) * n) by ring,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ hq0]
    ring
  simp_rw [ht, tsum_mul_left]

private lemma series_sign (q : ℂ) (k : ℕ) (l e s : ℤ) :
    thetaSeries q k l (e + 2 * s) = thetaSeries q k l e := by
  have hs : (-1 : ℂ) ^ (e + 2 * s) = (-1 : ℂ) ^ e := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul (-1 : ℂ) 2 s]
    norm_num
  simp only [thetaSeries, hs]

private def reverseLatticeEquiv (a : ℤ) : Fin 9 × (ℤ × ℤ) ≃ ℤ × ℤ :=
  (Equiv.prodCongr (Equiv.refl _) ((shearEquiv (-a)).trans (Equiv.prodComm _ _))).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr residueEquiv (Equiv.refl _)).trans (shearEquiv 1)))

private lemma reverseLatticeEquiv_apply (a b : ℕ) (hab : a + b = 9)
    (r : Fin 9) (u v : ℤ) :
    reverseLatticeEquiv a (r, (u, v)) =
      (u + b * v + ((r.val : ℤ) - 4), u - a * v) := by
  have hab' : (a : ℤ) + b = 9 := by exact_mod_cast hab
  change (9 * v + r.val - 4 + 1 * (u + -a * v), u + -a * v) = _
  apply Prod.ext
  · linear_combination -v * hab'
  · ring

private def binaryLatticeEquiv : Fin 9 × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := fun (r, (u, v)) => (u + 4 * v, 2 * u - v - ((r.val : ℤ) - 4))
  invFun := fun (i, j) =>
    let r := residueEquiv.symm (2 * i - j)
    (r.1, (i - 4 * r.2, r.2))
  left_inv := by
    rintro ⟨r, u, v⟩
    dsimp
    have h : 2 * (u + 4 * v) - (2 * u - v - ((r.val : ℤ) - 4)) =
        residueEquiv (r, v) := by change _ = 9 * v + r.val - 4; ring
    rw [h, Equiv.symm_apply_apply]
    dsimp
    congr 1
    ring
  right_inv := by
    rintro ⟨i, j⟩
    dsimp
    have h := residueEquiv.apply_symm_apply (2 * i - j)
    change 9 * (residueEquiv.symm (2 * i - j)).2 +
      ((residueEquiv.symm (2 * i - j)).1.val : ℤ) - 4 = 2 * i - j at h
    apply Prod.ext
    · ring
    · linear_combination -h

private noncomputable def quadraticTerm (q : ℂ) (k : ℕ) (l e n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (e * n) * q ^ ((k : ℤ) * n * n + l * n)

private lemma series_transform {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (m n k j : ℕ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hj : 0 < j)
    (a b c d : ℤ) (E : Fin 9 × (ℤ × ℤ) ≃ ℤ × ℤ)
    (coef : Fin 9 → ℂ) (l₁ l₂ : Fin 9 → ℤ)
    (ht : ∀ r u v, quadraticTerm q m 0 a (E (r, (u, v))).1 *
      quadraticTerm q n 0 b (E (r, (u, v))).2 =
        coef r * (quadraticTerm q k (l₁ r) c u * quadraticTerm q j (l₂ r) d v)) :
    thetaSeries q m 0 a * thetaSeries q n 0 b =
      ∑ r : Fin 9, coef r * thetaSeries q k (l₁ r) c * thetaSeries q j (l₂ r) d := by
  have hs := summable_mul_of_summable_norm (series_summable hq hq0 m hm 0 a)
    (series_summable hq hq0 n hn 0 b)
  simp_rw [series_eq hq0]
  rw [tsum_mul_tsum_of_summable_norm (series_summable hq hq0 m hm 0 a)
    (series_summable hq hq0 n hn 0 b), ← E.tsum_eq]
  have he := E.summable_iff.mpr hs
  change Summable (fun p : Fin 9 × (ℤ × ℤ) =>
    quadraticTerm q m 0 a (E p).1 * quadraticTerm q n 0 b (E p).2) at he
  change (∑' p : Fin 9 × (ℤ × ℤ), quadraticTerm q m 0 a (E p).1 *
    quadraticTerm q n 0 b (E p).2) = _
  rw [he.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro r _
  simp_rw [ht, tsum_mul_left]
  simp only [quadraticTerm]
  rw [← tsum_mul_tsum_of_summable_norm
    (series_summable hq hq0 k hk (l₁ r) c) (series_summable hq hq0 j hj (l₂ r) d)]
  simp only [mul_assoc]

private lemma quadraticTerm_product {q : ℂ} (hq0 : q ≠ 0)
    (m n k j : ℕ) (a b c d i h u v l₁ l₂ e z : ℤ)
    (hs : a * i + b * h = e + c * u + d * v)
    (hp : (m : ℤ) * i * i + n * h * h =
      z + ((k : ℤ) * u * u + l₁ * u) + ((j : ℤ) * v * v + l₂ * v)) :
    quadraticTerm q m 0 a i * quadraticTerm q n 0 b h =
      ((-1 : ℂ) ^ e * q ^ z) *
        (quadraticTerm q k l₁ c u * quadraticTerm q j l₂ d v) := by
  simp only [quadraticTerm, zero_mul, add_zero]
  calc
    _ = (-1 : ℂ) ^ (a * i + b * h) * q ^ ((m : ℤ) * i * i + n * h * h) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ hq0]
      ring
    _ = _ := by
      rw [hs, hp]
      simp only [zpow_add₀ hq0, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      ring

private lemma reverse_product_split {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 9) :
    thetaSeries q a 0 1 * thetaSeries q b 0 0 =
      ∑ r : Fin 9, ((-1 : ℂ) ^ ((r.val : ℤ) - 4) * q ^ (a * ((r.val : ℤ) - 4) ^ 2)) *
        thetaSeries q 9 (2 * a * ((r.val : ℤ) - 4)) 1 *
        thetaSeries q (9 * a * b) (2 * a * b * ((r.val : ℤ) - 4)) b := by
  apply series_transform hq hq0 a b 9 (9 * a * b) ha hb (by decide)
    (by positivity) 1 0 1 b (reverseLatticeEquiv a)
  intro r u v
  rw [reverseLatticeEquiv_apply a b hab]
  apply quadraticTerm_product hq0
  · ring
  · have hab' : (a : ℤ) + b = 9 := by exact_mod_cast hab
    push_cast
    linear_combination (u * u + a * b * v * v) * hab'

private lemma binary_product_split {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    thetaSeries q 1 0 1 * thetaSeries q 2 0 1 =
      ∑ r : Fin 9, ((-1 : ℂ) ^ (-((r.val : ℤ) - 4)) * q ^ (2 * ((r.val : ℤ) - 4) ^ 2)) *
        thetaSeries q 9 (-8 * ((r.val : ℤ) - 4)) 3 *
        thetaSeries q 18 (4 * ((r.val : ℤ) - 4)) 3 := by
  apply series_transform hq hq0 1 2 9 18 (by decide) (by decide) (by decide)
    (by decide) 1 1 3 3 binaryLatticeEquiv
  intro r u v
  change quadraticTerm q 1 0 1 (u + 4 * v) *
    quadraticTerm q 2 0 1 (2 * u - v - ((r.val : ℤ) - 4)) = _
  apply quadraticTerm_product hq0 <;> norm_num <;> ring

private lemma pochhammer_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) (hk : 0 < k) :
    MetaMathlibExt.QPochhammer.qPochhammerInfRaw (q ^ k) (q ^ k) ≠ 0 := by
  have hpow : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  have hs := (summable_geometric_of_norm_lt_one hpow).mul_left (-(q ^ k))
  have hne (n : ℕ) : 1 + -(q ^ k) * (q ^ k) ^ n ≠ 0 := by
    have hlt : ‖(q ^ k) ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hpow (by omega)
    have hn : (q ^ k) ^ (n + 1) ≠ 1 := by
      intro hn
      exact (lt_irrefl (1 : ℝ)) (by simpa only [hn, norm_one] using hlt)
    simpa only [neg_mul, ← pow_succ', ← sub_eq_add_neg, sub_ne_zero] using Ne.symm hn
  simpa only [MetaMathlibExt.QPochhammer.qPochhammerInfRaw, neg_mul, ← sub_eq_add_neg] using
    tprod_one_add_ne_zero_of_summable hne hs.norm

private lemma series_diagonal (q : ℂ) (n : ℕ) (e : ℤ) :
    thetaSeries q n 0 e = ramanujanThetaRaw ((-1 : ℂ) ^ e * q ^ n)
      ((-1 : ℂ) ^ e * q ^ n) := by
  simp only [thetaSeries, add_zero, sub_zero, zpow_natCast]

private lemma series_eta {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) (hn : 0 < n) :
    let f := fun k : ℕ => MetaMathlibExt.QPochhammer.qPochhammerInfRaw (q ^ k) (q ^ k)
    thetaSeries q n 0 0 = f (2 * n) ^ 5 / (f n ^ 2 * f (4 * n) ^ 2) ∧
      thetaSeries q n 0 1 = f n ^ 2 / f (2 * n) ∧
      thetaSeries q (9 * n) (6 * n) 1 =
        f (3 * n) * f (18 * n) ^ 2 / (f (6 * n) * f (9 * n)) := by
  dsimp only
  let f := fun k : ℕ => MetaMathlibExt.QPochhammer.qPochhammerInfRaw (q ^ k) (q ^ k)
  have small (k : ℕ) (hk : 0 < k) : ‖q ^ (k * n)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (ne_of_gt (Nat.mul_pos hk hn))
  have heta := ramanujanTheta_eta_quotients (q := q ^ n) (by simpa using small 1 (by decide))
  have hphi : thetaSeries q n 0 0 * (f n ^ 2 * f (4 * n) ^ 2) = f (2 * n) ^ 5 := by
    simpa only [f, series_diagonal, zpow_zero, one_mul, ← pow_mul, Nat.mul_comm n] using heta.1
  have hneg : thetaSeries q n 0 1 * f (2 * n) = f n ^ 2 := by
    simpa only [f, series_diagonal, zpow_one, neg_one_mul, ← pow_mul, Nat.mul_comm n]
      using heta.2.2.1
  have h3 := ramanujanTheta_eta_quotients (small 3 (by decide))
  have h9 := ramanujanTheta_eta_quotients (small 9 (by decide))
  have hu := ramanujanTheta_one_five (q := -(q ^ (3 * n)))
    (by simpa only [norm_neg] using small 3 (by decide))
  have hu' : thetaSeries q (9 * n) (6 * n) 1 =
      MetaMathlibExt.QPochhammer.qPochhammerInfRaw (q ^ (3 * n)) (q ^ (6 * n)) *
        ramanujanThetaRaw (q ^ (9 * n)) (q ^ (27 * n)) := by
    have hx : thetaSeries q (9 * n) (6 * n) 1 =
        ramanujanThetaRaw (-(q ^ (3 * n))) (-(q ^ (15 * n))) := by
      rw [show (6 * (n : ℤ)) = 2 * n * (3 : ℕ) by ring,
        series_order_eighteen q n 3 (by decide)]
      norm_num
      rw [ramanujanThetaRaw_symm]
      congr 1 <;> congr 1 <;> rw [← pow_mul] <;> congr 1 <;> omega
    rw [hx]
    norm_num [neg_pow, ← pow_mul,
      show 3 * n * 2 = 6 * n by omega, show 3 * n * 3 = 9 * n by omega,
      show 3 * n * 5 = 15 * n by omega, show 9 * n * 3 = 27 * n by omega] at hu
    exact hu
  have hchi : MetaMathlibExt.QPochhammer.qPochhammerInfRaw (q ^ (3 * n)) (q ^ (6 * n)) *
      f (6 * n) = f (3 * n) := by
    simpa only [f, ← pow_mul, show 3 * n * 2 = 6 * n by omega] using h3.2.2.2.2.2.2
  have hpsi : ramanujanThetaRaw (q ^ (9 * n)) (q ^ (27 * n)) * f (9 * n) =
      f (18 * n) ^ 2 := by
    simpa only [f, ← pow_mul, show 9 * n * 2 = 18 * n by omega,
      show 9 * n * 3 = 27 * n by omega] using h9.2.1
  refine ⟨(eq_div_iff ?_).2 hphi, (eq_div_iff ?_).2 hneg, (eq_div_iff ?_).2 ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (pochhammer_ne_zero hq n hn))
      (pow_ne_zero _ (pochhammer_ne_zero hq (4 * n) (by omega)))
  · exact pochhammer_ne_zero hq (2 * n) (by omega)
  · exact mul_ne_zero (pochhammer_ne_zero hq (6 * n) (by omega))
      (pochhammer_ne_zero hq (9 * n) (by omega))
  · rw [hu']
    calc
      _ = (MetaMathlibExt.QPochhammer.qPochhammerInfRaw (q ^ (3 * n)) (q ^ (6 * n)) *
          f (6 * n)) * (ramanujanThetaRaw (q ^ (9 * n)) (q ^ (27 * n)) * f (9 * n)) := by
        dsimp only [f]
        ring
      _ = _ := by rw [hchi, hpsi]

private lemma theta_direct {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 9) :
    thetaSeries q (9 * a) (2 * a) 1 * thetaSeries q (9 * b) (2 * b) 1 +
        q ^ 3 * thetaSeries q (9 * a) (4 * a) 1 * thetaSeries q (9 * b) (4 * b) 1 +
        q ^ 15 * thetaSeries q (9 * a) (8 * a) 1 * thetaSeries q (9 * b) (8 * b) 1 =
      1 / (2 * q) * (thetaSeries q 1 0 0 * thetaSeries q (a * b) 0 1 -
        thetaSeries q (9 * a) 0 1 * thetaSeries q (9 * b) 0 1) -
        q ^ 8 * thetaSeries q (9 * a) (6 * a) 1 * thetaSeries q (9 * b) (6 * b) 1 := by
  have h := series_nine hq hq0 a b ha hb hab
  dsimp only at h
  simp only [mul_zero, mul_one, show 2 * (a : ℤ) * 2 = 4 * a by ring,
    show 2 * (b : ℤ) * 2 = 4 * b by ring,
    show 2 * (a : ℤ) * 3 = 6 * a by ring, show 2 * (b : ℤ) * 3 = 6 * b by ring,
    show 2 * (a : ℤ) * 4 = 8 * a by ring, show 2 * (b : ℤ) * 4 = 8 * b by ring] at h
  field_simp [hq0]
  linear_combination -h

private lemma series_weight_shift {q : ℂ} (hq0 : q ≠ 0)
    (k : ℕ) (l e s t : ℤ) :
    q ^ s * thetaSeries q k l e =
      (-1 : ℂ) ^ (e * t) * q ^ (s + (k : ℤ) * t * t + l * t) *
        thetaSeries q k (l + 2 * k * t) e := by
  rw [series_shift hq0 k l e t]
  calc
    _ = (-1 : ℂ) ^ (e * t) * (q ^ s * q ^ ((k : ℤ) * t * t + l * t)) *
        thetaSeries q k (l + 2 * k * t) e := by ring
    _ = _ := by rw [← zpow_add₀ hq0, add_assoc]

private lemma theta_mixed_twenty {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    thetaSeries q 4 0 1 * thetaSeries q 5 0 0 =
      thetaSeries q 9 0 1 * thetaSeries q 180 0 1 -
        2 * q ^ 4 * thetaSeries q 9 8 1 * thetaSeries q 180 40 1 -
        2 * q ^ 9 * thetaSeries q 9 2 1 * thetaSeries q 180 80 1 +
        2 * q ^ 21 * thetaSeries q 9 6 1 * thetaSeries q 180 120 1 +
        2 * q ^ 36 * thetaSeries q 9 4 1 * thetaSeries q 180 160 1 := by
  have h := reverse_product_split hq hq0 4 5 (by decide) (by decide) (by decide)
  norm_num at h
  have hsign (l : ℤ) : thetaSeries q 180 l 5 = thetaSeries q 180 l 1 :=
    series_sign q 180 l 1 2
  simp_rw [hsign] at h
  norm_num [Fin.sum_univ_succ] at h
  rw [series_neg q 9 32 1, series_neg q 180 160 1,
    series_neg q 9 24 1, series_neg q 180 120 1,
    series_neg q 9 16 1, series_neg q 180 80 1,
    series_neg q 9 8 1, series_neg q 180 40 1] at h
  have h16 := series_weight_shift hq0 9 16 1 16 (-1)
  have h24 := series_weight_shift hq0 9 24 1 36 (-1)
  have h32 := series_weight_shift hq0 9 32 1 64 (-2)
  norm_num at h16 h24 h32
  rw [series_neg q 9 2 1] at h16
  rw [series_neg q 9 4 1] at h32
  rw [h16, h24, h32] at h
  linear_combination h

private lemma theta_mixed_fourteen {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    thetaSeries q 2 0 1 * thetaSeries q 7 0 0 =
      thetaSeries q 9 0 1 * thetaSeries q 126 0 1 -
        2 * q ^ 2 * thetaSeries q 9 4 1 * thetaSeries q 126 28 1 +
        2 * q ^ 8 * thetaSeries q 9 8 1 * thetaSeries q 126 56 1 +
        2 * q ^ 15 * thetaSeries q 9 6 1 * thetaSeries q 126 84 1 -
        2 * q ^ 25 * thetaSeries q 9 2 1 * thetaSeries q 126 112 1 := by
  have h := reverse_product_split hq hq0 2 7 (by decide) (by decide) (by decide)
  norm_num at h
  have hsign (l : ℤ) : thetaSeries q 126 l 7 = thetaSeries q 126 l 1 :=
    series_sign q 126 l 1 3
  simp_rw [hsign] at h
  norm_num [Fin.sum_univ_succ] at h
  rw [series_neg q 9 16 1, series_neg q 126 112 1,
    series_neg q 9 12 1, series_neg q 126 84 1,
    series_neg q 9 8 1, series_neg q 126 56 1,
    series_neg q 9 4 1, series_neg q 126 28 1] at h
  have h12 := series_weight_shift hq0 9 12 1 18 (-1)
  have h16 := series_weight_shift hq0 9 16 1 32 (-1)
  norm_num at h12 h16
  rw [series_neg q 9 6 1] at h12
  rw [series_neg q 9 2 1] at h16
  rw [h12, h16] at h
  linear_combination h

private lemma theta_mixed_two {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    thetaSeries q 1 0 1 * thetaSeries q 2 0 1 =
      thetaSeries q 9 0 1 * thetaSeries q 18 0 1 -
        2 * q ^ 2 * thetaSeries q 9 8 1 * thetaSeries q 18 4 1 -
        2 * q * thetaSeries q 9 2 1 * thetaSeries q 18 8 1 +
        2 * q ^ 3 * thetaSeries q 9 6 1 * thetaSeries q 18 12 1 +
        2 * q ^ 4 * thetaSeries q 9 4 1 * thetaSeries q 18 16 1 := by
  have h := binary_product_split hq hq0
  have hsign (k : ℕ) (l : ℤ) : thetaSeries q k l 3 = thetaSeries q k l 1 :=
    series_sign q k l 1 1
  simp_rw [hsign] at h
  norm_num [Fin.sum_univ_succ] at h
  rw [series_neg q 9 32 1, series_neg q 18 16 1,
    series_neg q 9 24 1, series_neg q 18 12 1,
    series_neg q 9 16 1, series_neg q 18 8 1,
    series_neg q 9 8 1, series_neg q 18 4 1] at h
  have h16 := series_weight_shift hq0 9 16 1 8 (-1)
  have h24 := series_weight_shift hq0 9 24 1 18 (-1)
  have h32 := series_weight_shift hq0 9 32 1 32 (-2)
  norm_num at h16 h24 h32
  rw [series_neg q 9 2 1] at h16
  rw [series_neg q 9 4 1] at h32
  rw [h16, h24, h32] at h
  linear_combination h

private lemma series_P (q : ℂ) (n : ℕ) :
    thetaSeries q (9 * n) (2 * n) 1 =
      ramanujanThetaRaw (-(q ^ n) ^ 7) (-(q ^ n) ^ 11) := by
  have h := series_order_eighteen q n 1 (by decide)
  norm_num at h
  exact h.trans (ramanujanThetaRaw_symm _ _)

private lemma series_Q (q : ℂ) (n : ℕ) :
    thetaSeries q (9 * n) (4 * n) 1 =
      ramanujanThetaRaw (-(q ^ n) ^ 5) (-(q ^ n) ^ 13) := by
  have h := series_order_eighteen q n 2 (by decide)
  norm_num at h
  convert h.trans (ramanujanThetaRaw_symm _ _) using 1
  congr 1
  ring

private lemma series_R (q : ℂ) (n : ℕ) :
    thetaSeries q (9 * n) (8 * n) 1 =
      ramanujanThetaRaw (-(q ^ n)) (-(q ^ n) ^ 17) := by
  have h := series_order_eighteen q n 4 (by decide)
  norm_num at h
  convert h.trans (ramanujanThetaRaw_symm _ _) using 1
  congr 1
  ring

private lemma mixed_relation_two {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    thetaSeries q 9 2 1 * thetaSeries q 18 8 1 -
        q ^ 3 * thetaSeries q 9 4 1 * thetaSeries q 18 16 1 +
        q * thetaSeries q 9 8 1 * thetaSeries q 18 4 1 =
      1 / (2 * q) * (thetaSeries q 9 0 1 * thetaSeries q 18 0 1 -
        thetaSeries q 1 0 1 * thetaSeries q 2 0 1) +
        q ^ 2 * thetaSeries q 9 6 1 * thetaSeries q 18 12 1 := by
  have h := theta_mixed_two hq hq0
  field_simp [hq0]
  linear_combination h

private lemma mixed_relation_twenty {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    q ^ 5 * thetaSeries q 9 2 1 * thetaSeries q 180 80 1 -
        q ^ 32 * thetaSeries q 9 4 1 * thetaSeries q 180 160 1 +
        thetaSeries q 9 8 1 * thetaSeries q 180 40 1 =
      1 / (2 * q ^ 4) * (thetaSeries q 9 0 1 * thetaSeries q 180 0 1 -
        thetaSeries q 4 0 1 * thetaSeries q 5 0 0) +
        q ^ 17 * thetaSeries q 9 6 1 * thetaSeries q 180 120 1 := by
  have h := theta_mixed_twenty hq hq0
  field_simp [hq0]
  linear_combination h

private lemma mixed_relation_fourteen {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    q ^ 23 * thetaSeries q 9 2 1 * thetaSeries q 126 112 1 +
        thetaSeries q 9 4 1 * thetaSeries q 126 28 1 -
        q ^ 6 * thetaSeries q 9 8 1 * thetaSeries q 126 56 1 =
      1 / (2 * q ^ 2) * (thetaSeries q 9 0 1 * thetaSeries q 126 0 1 -
        thetaSeries q 2 0 1 * thetaSeries q 7 0 0) +
        q ^ 13 * thetaSeries q 9 6 1 * thetaSeries q 126 84 1 := by
  have h := theta_mixed_fourteen hq hq0
  field_simp [hq0]
  linear_combination h

/-- **Modular relations for the order-eighteen Rogers–Ramanujan–Slater functions.** Let $q$ be
a complex number with $0 < |q| < 1$. Write $(a;q)_\infty = \prod_{n \ge 0} (1 - a q^n)$ and
$f_k = (q^k;q^k)_\infty$, let $f(a,b) = \sum_{n \in \mathbb{Z}} a^{n(n+1)/2} b^{n(n-1)/2}$ be
Ramanujan's theta function, and set $P_n = f(-q^{7n},-q^{11n})/f_{6n}$,
$Q_n = f(-q^{5n},-q^{13n})/f_{6n}$ and $R_n = f(-q^n,-q^{17n})/f_{6n}$. Then the following seven
relations hold.

$$P_1 P_8 + q^3 Q_1 Q_8 + q^{15} R_1 R_8 = \frac{1}{2q f_6 f_{48}} \left(
\frac{f_2^5 f_8^2}{f_1^2 f_4^2 f_{16}} - \frac{f_9^2 f_{72}^2}{f_{18} f_{144}}\right) -
q^8 \frac{f_3 f_{18}^2 f_{24} f_{144}^2}{f_6^2 f_9 f_{48}^2 f_{72}}$$

$$P_2 P_7 + q^3 Q_2 Q_7 + q^{15} R_2 R_7 = \frac{1}{2q f_{12} f_{42}} \left(
\frac{f_2^5 f_{14}^2}{f_1^2 f_4^2 f_{28}} - \frac{f_{18}^2 f_{63}^2}{f_{36} f_{126}}\right) -
q^8 \frac{f_6 f_{21} f_{36}^2 f_{126}^2}{f_{12}^2 f_{18} f_{42}^2 f_{63}}$$

$$P_3 P_6 + q^3 Q_3 Q_6 + q^{15} R_3 R_6 = \frac{1}{2q} \left(
\frac{f_2^5 f_{18}}{f_1^2 f_4^2 f_{36}^2} - \frac{f_{27}^2 f_{54}^2}{f_{18} f_{36} f_{54} f_{108}}
\right) - q^8 \frac{f_9 f_{54}^2 f_{108}^2}{f_{18} f_{27} f_{36}^2 f_{54}}$$

$$P_4 P_5 + q^3 Q_4 Q_5 + q^{15} R_4 R_5 = \frac{1}{2q f_{24} f_{30}} \left(
\frac{f_2^5 f_{20}^2}{f_1^2 f_4^2 f_{40}} - \frac{f_{36}^2 f_{45}^2}{f_{72} f_{90}}\right) -
q^8 \frac{f_{12} f_{15} f_{72}^2 f_{90}^2}{f_{24}^2 f_{30}^2 f_{36} f_{45}}$$

$$P_1 Q_2 - q^3 Q_1 R_2 + q R_1 P_2 = \frac{1}{2q f_6 f_{12}} \left(
\frac{f_9^2 f_{18}}{f_{36}} - \frac{f_1^2 f_2}{f_4}\right) +
q^2 \frac{f_3 f_{18} f_{36}^2}{f_6 f_9 f_{12}^2}$$

$$q^5 P_1 Q_{20} - q^{32} Q_1 R_{20} + R_1 P_{20} = \frac{1}{2q^4 f_6 f_{120}} \left(
\frac{f_9^2 f_{180}^2}{f_{18} f_{360}} - \frac{f_4^2 f_{10}^5}{f_5^2 f_8 f_{20}^2}\right) +
q^{17} \frac{f_3 f_{18}^2 f_{60} f_{360}^2}{f_6^2 f_9 f_{120}^2 f_{180}}$$

$$q^{23} P_1 R_{14} + Q_1 P_{14} - q^6 R_1 Q_{14} = \frac{1}{2q^2 f_6 f_{84}} \left(
\frac{f_9^2 f_{126}^2}{f_{18} f_{252}} - \frac{f_2^2 f_{14}^5}{f_4 f_7^2 f_{28}^2}\right) +
q^{13} \frac{f_3 f_{18}^2 f_{42} f_{252}^2}{f_6^2 f_9 f_{84}^2 f_{126}}$$

These are the source's relations (12)–(18), in order, for $P_n = P(q^n)$, $Q_n = Q(q^n)$ and
$R_n = R(q^n)$, where $P(q) = f(-q^7,-q^{11})/f(-q^6)$, $Q(q) = f(-q^5,-q^{13})/f(-q^6)$ and
$R(q) = f(-q,-q^{17})/f(-q^6)$ are the order-eighteen functions and $f(-q^6) = f_6$.

Deviation: in (14), the third relation, the paper prints $f_{48}$ in the last denominator; that
is false (the coefficients of $q^{56}$ of the two sides are $0$ and $-1$). The statement uses
$f_{54}$, the $f_{6n}$ factor that (12), (13) and (15) carry at this place ($f_{48} = f_{6 \cdot 8}$
is the value from (12)); with $f_{54}$ the relation checks exactly through $q^{198}$.

Source: A. Vanitha, M. P. Chaudhary, and Madiha Khanum, *Modular Relations for the
Rogers-Ramanujan-Slater Type Functions of Order Eighteen with Applications to Partitions*,
INTEGERS 24 (2024), Article A103, Theorem 1, Equations (12)-(18) (`integers-2024-A103-thm-1`). -/
public theorem slaterOrderEighteen_modular_relations {q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) :
    let f : ℕ → ℂ := fun k => qPochhammerInfRaw (q ^ k) (q ^ k)
    let P : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n) ^ 7) (-(q ^ n) ^ 11) / f (6 * n)
    let Q : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n) ^ 5) (-(q ^ n) ^ 13) / f (6 * n)
    let R : ℕ → ℂ := fun n => ramanujanThetaRaw (-(q ^ n)) (-(q ^ n) ^ 17) / f (6 * n)
    (P 1 * P 8 + q ^ 3 * Q 1 * Q 8 + q ^ 15 * R 1 * R 8 =
        1 / (2 * q * f 6 * f 48) *
            (f 2 ^ 5 * f 8 ^ 2 / (f 1 ^ 2 * f 4 ^ 2 * f 16) -
              f 9 ^ 2 * f 72 ^ 2 / (f 18 * f 144)) -
          q ^ 8 * (f 3 * f 18 ^ 2 * f 24 * f 144 ^ 2 / (f 6 ^ 2 * f 9 * f 48 ^ 2 * f 72))) ∧
      (P 2 * P 7 + q ^ 3 * Q 2 * Q 7 + q ^ 15 * R 2 * R 7 =
        1 / (2 * q * f 12 * f 42) *
            (f 2 ^ 5 * f 14 ^ 2 / (f 1 ^ 2 * f 4 ^ 2 * f 28) -
              f 18 ^ 2 * f 63 ^ 2 / (f 36 * f 126)) -
          q ^ 8 * (f 6 * f 21 * f 36 ^ 2 * f 126 ^ 2 / (f 12 ^ 2 * f 18 * f 42 ^ 2 * f 63))) ∧
      (P 3 * P 6 + q ^ 3 * Q 3 * Q 6 + q ^ 15 * R 3 * R 6 =
        1 / (2 * q) *
            (f 2 ^ 5 * f 18 / (f 1 ^ 2 * f 4 ^ 2 * f 36 ^ 2) -
              f 27 ^ 2 * f 54 ^ 2 / (f 18 * f 36 * f 54 * f 108)) -
          q ^ 8 * (f 9 * f 54 ^ 2 * f 108 ^ 2 / (f 18 * f 27 * f 36 ^ 2 * f 54))) ∧
      (P 4 * P 5 + q ^ 3 * Q 4 * Q 5 + q ^ 15 * R 4 * R 5 =
        1 / (2 * q * f 24 * f 30) *
            (f 2 ^ 5 * f 20 ^ 2 / (f 1 ^ 2 * f 4 ^ 2 * f 40) -
              f 36 ^ 2 * f 45 ^ 2 / (f 72 * f 90)) -
          q ^ 8 * (f 12 * f 15 * f 72 ^ 2 * f 90 ^ 2 / (f 24 ^ 2 * f 30 ^ 2 * f 36 * f 45))) ∧
      (P 1 * Q 2 - q ^ 3 * Q 1 * R 2 + q * R 1 * P 2 =
        1 / (2 * q * f 6 * f 12) * (f 9 ^ 2 * f 18 / f 36 - f 1 ^ 2 * f 2 / f 4) +
          q ^ 2 * (f 3 * f 18 * f 36 ^ 2 / (f 6 * f 9 * f 12 ^ 2))) ∧
      (q ^ 5 * P 1 * Q 20 - q ^ 32 * Q 1 * R 20 + R 1 * P 20 =
        1 / (2 * q ^ 4 * f 6 * f 120) *
            (f 9 ^ 2 * f 180 ^ 2 / (f 18 * f 360) -
              f 4 ^ 2 * f 10 ^ 5 / (f 5 ^ 2 * f 8 * f 20 ^ 2)) +
          q ^ 17 * (f 3 * f 18 ^ 2 * f 60 * f 360 ^ 2 / (f 6 ^ 2 * f 9 * f 120 ^ 2 * f 180))) ∧
      (q ^ 23 * P 1 * R 14 + Q 1 * P 14 - q ^ 6 * R 1 * Q 14 =
        1 / (2 * q ^ 2 * f 6 * f 84) *
            (f 9 ^ 2 * f 126 ^ 2 / (f 18 * f 252) -
              f 2 ^ 2 * f 14 ^ 5 / (f 4 * f 7 ^ 2 * f 28 ^ 2)) +
          q ^ 13 * (f 3 * f 18 ^ 2 * f 42 * f 252 ^ 2 / (f 6 ^ 2 * f 9 * f 84 ^ 2 * f 126)))
    := by
  dsimp only
  simp only [pow_one]
  let f : ℕ → ℂ := fun k => qPochhammerInfRaw (q ^ k) (q ^ k)
  have hne (k : ℕ) (hk : 0 < k) : f k ≠ 0 := pochhammer_ne_zero hq k hk
  dsimp only [f] at hne
  have h1 := theta_direct hq hq0 1 8 (by decide) (by decide) (by decide)
  rw [series_P q 1, series_P q 8, series_Q q 1, series_Q q 8, series_R q 1, series_R q 8] at h1
  rw [(series_eta hq 1 (by decide)).1,
    (series_eta hq 8 (by decide)).2.1,
    (series_eta hq 9 (by decide)).2.1,
    (series_eta hq 72 (by decide)).2.1,
    (series_eta hq 1 (by decide)).2.2,
    (series_eta hq 8 (by decide)).2.2] at h1
  dsimp only at h1
  simp only [pow_one] at h1
  have h2 := theta_direct hq hq0 2 7 (by decide) (by decide) (by decide)
  rw [series_P q 2, series_P q 7, series_Q q 2, series_Q q 7, series_R q 2, series_R q 7] at h2
  rw [(series_eta hq 1 (by decide)).1,
    (series_eta hq 14 (by decide)).2.1,
    (series_eta hq 18 (by decide)).2.1,
    (series_eta hq 63 (by decide)).2.1,
    (series_eta hq 2 (by decide)).2.2,
    (series_eta hq 7 (by decide)).2.2] at h2
  dsimp only at h2
  simp only [pow_one] at h2
  have h3 := theta_direct hq hq0 3 6 (by decide) (by decide) (by decide)
  rw [series_P q 3, series_P q 6, series_Q q 3, series_Q q 6, series_R q 3, series_R q 6] at h3
  rw [(series_eta hq 1 (by decide)).1,
    (series_eta hq 18 (by decide)).2.1,
    (series_eta hq 27 (by decide)).2.1,
    (series_eta hq 54 (by decide)).2.1,
    (series_eta hq 3 (by decide)).2.2,
    (series_eta hq 6 (by decide)).2.2] at h3
  dsimp only at h3
  simp only [pow_one] at h3
  have h4 := theta_direct hq hq0 4 5 (by decide) (by decide) (by decide)
  rw [series_P q 4, series_P q 5, series_Q q 4, series_Q q 5, series_R q 4, series_R q 5] at h4
  rw [(series_eta hq 1 (by decide)).1,
    (series_eta hq 20 (by decide)).2.1,
    (series_eta hq 36 (by decide)).2.1,
    (series_eta hq 45 (by decide)).2.1,
    (series_eta hq 4 (by decide)).2.2,
    (series_eta hq 5 (by decide)).2.2] at h4
  dsimp only at h4
  simp only [pow_one] at h4
  have hP1 := series_P q 1
  have hP2 := series_P q 2
  have hP14 := series_P q 14
  have hP20 := series_P q 20
  have hQ1 := series_Q q 1
  have hQ2 := series_Q q 2
  have hQ14 := series_Q q 14
  have hQ20 := series_Q q 20
  have hR1 := series_R q 1
  have hR2 := series_R q 2
  have hR14 := series_R q 14
  have hR20 := series_R q 20
  have he1 := series_eta hq 1 (by decide)
  have he2 := series_eta hq 2 (by decide)
  have he4 := series_eta hq 4 (by decide)
  have he5 := series_eta hq 5 (by decide)
  have he7 := series_eta hq 7 (by decide)
  have he9 := series_eta hq 9 (by decide)
  have he14 := series_eta hq 14 (by decide)
  have he18 := series_eta hq 18 (by decide)
  have he20 := series_eta hq 20 (by decide)
  have he126 := series_eta hq 126 (by decide)
  have he180 := series_eta hq 180 (by decide)
  norm_num at hP1 hP2 hP14 hP20 hQ1 hQ2 hQ14 hQ20 hR1 hR2 hR14 hR20 he1 he2 he4 he5 he7 he9 he14
  norm_num at he18 he20 he126 he180
  have h5 := mixed_relation_two hq hq0
  rw [hP1, hQ2, hQ1, hR2, hR1, hP2] at h5
  rw [he9.2.1, he18.2.1, he1.2.1, he2.2.1, he1.2.2, he2.2.2] at h5
  have h6 := mixed_relation_twenty hq hq0
  rw [hP1, hQ20, hQ1, hR20, hR1, hP20] at h6
  rw [he9.2.1, he180.2.1, he4.2.1, he5.1, he1.2.2, he20.2.2] at h6
  have h7 := mixed_relation_fourteen hq hq0
  rw [hP1, hR14, hQ1, hP14, hR1, hQ14] at h7
  rw [he9.2.1, he126.2.1, he2.2.1, he7.1, he1.2.2, he14.2.2] at h7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert congrArg (fun z : ℂ => z / (f 6 * f 48)) h1 using 1 <;>
      dsimp only [f] <;>
      field_simp [hq0, hne 1 (by decide),
        hne 4 (by decide),
        hne 6 (by decide),
        hne 9 (by decide),
        hne 16 (by decide),
        hne 18 (by decide),
        hne 48 (by decide),
        hne 72 (by decide),
        hne 144 (by decide)]
  · convert congrArg (fun z : ℂ => z / (f 12 * f 42)) h2 using 1 <;>
      dsimp only [f] <;>
      field_simp [hq0, hne 1 (by decide),
        hne 4 (by decide),
        hne 12 (by decide),
        hne 18 (by decide),
        hne 28 (by decide),
        hne 36 (by decide),
        hne 42 (by decide),
        hne 63 (by decide),
        hne 126 (by decide)]
  · convert congrArg (fun z : ℂ => z / (f 18 * f 36)) h3 using 1 <;>
      dsimp only [f] <;>
      field_simp [hq0, hne 1 (by decide),
        hne 4 (by decide),
        hne 18 (by decide),
        hne 27 (by decide),
        hne 36 (by decide),
        hne 54 (by decide),
        hne 108 (by decide)]
  · convert congrArg (fun z : ℂ => z / (f 24 * f 30)) h4 using 1 <;>
      dsimp only [f] <;>
      field_simp [hq0, hne 1 (by decide),
        hne 4 (by decide),
        hne 24 (by decide),
        hne 30 (by decide),
        hne 36 (by decide),
        hne 40 (by decide),
        hne 45 (by decide),
        hne 72 (by decide),
        hne 90 (by decide)]
  · convert congrArg (fun z : ℂ => z / (f 6 * f 12)) h5 using 1 <;>
      dsimp only [f] <;>
      field_simp [hq0, hne 2 (by decide),
        hne 4 (by decide),
        hne 6 (by decide),
        hne 9 (by decide),
        hne 12 (by decide),
        hne 36 (by decide)]
  · convert congrArg (fun z : ℂ => z / (f 6 * f 120)) h6 using 1 <;>
      dsimp only [f] <;>
      field_simp [hq0, hne 5 (by decide),
        hne 6 (by decide),
        hne 8 (by decide),
        hne 9 (by decide),
        hne 18 (by decide),
        hne 20 (by decide),
        hne 120 (by decide),
        hne 180 (by decide),
        hne 360 (by decide)]
  · convert congrArg (fun z : ℂ => z / (f 6 * f 84)) h7 using 1 <;>
      dsimp only [f] <;>
      field_simp [hq0, hne 4 (by decide),
        hne 6 (by decide),
        hne 7 (by decide),
        hne 9 (by decide),
        hne 18 (by decide),
        hne 28 (by decide),
        hne 84 (by decide),
        hne 126 (by decide),
        hne 252 (by decide)]

end

end MetaMathlibExt
