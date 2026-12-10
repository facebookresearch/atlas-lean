/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProduct
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanOneTwo
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPhiDissection
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi

/-!
# Three-dissection of the quotient of the fourth and first Euler products

For complex `q` with `‖q‖ < 1`, this module proves the three-dissection of `f₄ / f₁`,
where `fₖ = (q^k;q^k)∞`. Ramanujan's theta product formula gives two Euler-product relations
at `q³`. Combining them with the psi and phi dissections gives the quotient identity after
canceling nonzero Euler products. The value `q = 0` is treated separately.

## References

- Robson da Silva, *Extending Congruences for the Number of Smallest Parts in Overpartitions with
  Smallest Part Even*, INTEGERS 26 (2026), Article A62, Lemma 2.
-/

namespace MetaMathlibExt

open QPochhammer

local notation "P" => qPochhammerInfRaw

private lemma norm_power (x : ℂ) (hx : ‖x‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖x ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hx hk

private lemma diagonal_nonzero (x : ℂ) (hx : ‖x‖ < 1) : P x x ≠ 0 := by
  simp only [qPochhammerInfRaw, sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n he
    have heq : x ^ (n + 1) = 1 := by rw [pow_succ']; linear_combination -he
    have hn := norm_power x hx (n + 1) (Nat.succ_ne_zero n)
    simp only [heq, norm_one, lt_self_iff_false] at hn
  · simpa [norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left ‖x‖

private lemma negative_diagonal (x : ℂ) (hx : ‖x‖ < 1) :
    P (-x) (-x) = P (x ^ 2) (x ^ 2) ^ 3 / (P x x * P (x ^ 4) (x ^ 4)) := by
  have hs := qPochhammerInfRaw_split (-x) (-x) (by simpa using hx) 2
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
    neg_sq, neg_mul_neg] at hs
  rw [(ramanujan_psi_f_chi_eq_qPochhammer x hx).2.2.1] at hs
  rw [hs]
  ring_nf

private lemma theta_diagonal (x : ℂ) (hx : ‖x‖ < 1) :
    ramanujanThetaRaw (-x) (-x) = P x x ^ 2 / P (x ^ 2) (x ^ 2) ∧
      ramanujanThetaRaw x x =
        P (x ^ 2) (x ^ 2) ^ 5 / (P x x ^ 2 * P (x ^ 4) (x ^ 4) ^ 2) := by
  have n₂ := diagonal_nonzero (x ^ 2) (norm_power x hx 2 (by decide))
  constructor
  · rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (a := -x) (b := -x)
      (by rw [neg_mul_neg, ← pow_two]; exact norm_power x hx 2 (by decide))]
    simp only [neg_neg, ← pow_two, neg_sq]
    rw [(ramanujan_psi_f_chi_eq_qPochhammer x hx).2.2.2]
    field_simp
  · rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (a := x) (b := x)
      (by rw [← pow_two]; exact norm_power x hx 2 (by decide))]
    simp only [← pow_two]
    rw [(ramanujan_psi_f_chi_eq_qPochhammer x hx).2.2.1]
    ring

private lemma theta_euler (x : ℂ) (hx : ‖x‖ < 1) :
    ramanujanThetaRaw (-x) (-x ^ 2) = P x x := by
  have h := (ramanujan_psi_f_chi_eq_qPochhammer (-x) (by simpa using hx)).2.1
  simp only [neg_sq, Even.neg_pow (by decide : Even 4), negative_diagonal x hx] at h
  rw [h]
  have n₁ := diagonal_nonzero x hx
  have n₂ := diagonal_nonzero (x ^ 2) (norm_power x hx 2 (by decide))
  have n₄ := diagonal_nonzero (x ^ 4) (norm_power x hx 4 (by decide))
  field_simp

private lemma theta_one_two (x : ℂ) (hx : ‖x‖ < 1) :
    ramanujanThetaRaw x (x ^ 2) =
      P (x ^ 2) (x ^ 2) * P (x ^ 3) (x ^ 3) ^ 2 /
        (P x x * P (x ^ 6) (x ^ 6)) := by
  have h := ramanujanTheta_one_two hx
  rw [(ramanujan_psi_f_chi_eq_qPochhammer x hx).2.2.2,
    (theta_diagonal (x ^ 3) (norm_power x hx 3 (by decide))).1] at h
  simp only [← pow_mul] at h
  have n₁ := diagonal_nonzero x hx
  have n₂ := diagonal_nonzero (x ^ 2) (norm_power x hx 2 (by decide))
  have n₆ := diagonal_nonzero (x ^ 6) (norm_power x hx 6 (by decide))
  field_simp at h ⊢
  linear_combination h

private lemma theta_one_five (x : ℂ) (hx : ‖x‖ < 1) :
    ramanujanThetaRaw x (x ^ 5) =
      P (x ^ 2) (x ^ 2) ^ 2 * P (x ^ 3) (x ^ 3) * P (x ^ 12) (x ^ 12) /
        (P x x * P (x ^ 4) (x ^ 4) * P (x ^ 6) (x ^ 6)) := by
  have hs := qPochhammerInfRaw_split (-x) (x ^ 2) (norm_power x hx 2 (by decide)) 3
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, mul_one, ← pow_mul] at hs
  norm_num only at hs
  rw [show -x * x ^ 2 = -(x ^ 3) by ring,
    show -x * x ^ 4 = -(x ^ 5) by ring] at hs
  have hp : ramanujanThetaRaw x (x ^ 5) * P (-(x ^ 3)) (x ^ 6) =
      P (x ^ 6) (x ^ 6) * P (-x) (x ^ 2) := by
    rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (a := x) (b := x ^ 5)
      (by rw [← pow_succ']; exact norm_power x hx 6 (by decide)), hs]
    rw [show x * x ^ 5 = x ^ 6 by ring]
    ring_nf
  have hc := (ramanujan_psi_f_chi_eq_qPochhammer (x ^ 3)
    (norm_power x hx 3 (by decide))).2.2.1
  simp only [← pow_mul] at hc
  norm_num only at hc
  rw [(ramanujan_psi_f_chi_eq_qPochhammer x hx).2.2.1, hc] at hp
  have n₁ := diagonal_nonzero x hx
  have n₃ := diagonal_nonzero (x ^ 3) (norm_power x hx 3 (by decide))
  have n₄ := diagonal_nonzero (x ^ 4) (norm_power x hx 4 (by decide))
  have n₆ := diagonal_nonzero (x ^ 6) (norm_power x hx 6 (by decide))
  have n₁₂ := diagonal_nonzero (x ^ 12) (norm_power x hx 12 (by decide))
  field_simp at hp ⊢
  linear_combination hp

private lemma theta_one (x : ℂ) (hx : ‖x‖ < 1) :
    ramanujanThetaRaw 1 x = 2 * P (x ^ 2) (x ^ 2) ^ 2 / P x x := by
  have n₁ := diagonal_nonzero x hx
  have hp : P x x * P (-x) x = P (x ^ 2) (x ^ 2) := by
    apply ((hasProd_qPochhammerInf x x hx).mul
      (hasProd_qPochhammerInf (-x) x hx)).unique
    exact (hasProd_qPochhammerInf (x ^ 2) (x ^ 2)
      (norm_power x hx 2 (by decide))).congr_fun fun n => by ring
  have hh : P (-1) x = 2 * P (-x) x := by
    have ht := hasProd_qPochhammerInf (-x) x hx
    have htail : HasProd (fun n : ℕ => 1 - (-1 : ℂ) * x ^ (n + 1)) (P (-x) x) :=
      ht.congr_fun fun n => by rw [pow_succ]; ring
    rw [qPochhammerInfRaw_eq_tprod, tprod_eq_zero_mul' htail.multipliable,
      htail.tprod_eq]
    norm_num
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (by simpa using hx)]
  simp only [one_mul, hh]
  rw [← hp]
  field_simp

private lemma theta_square_relations (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    ramanujanThetaRaw x (x ^ 2) ^ 2 =
        ramanujanThetaRaw (x ^ 3) (x ^ 3) * ramanujanThetaRaw (x ^ 2) (x ^ 4) +
          x * ramanujanThetaRaw 1 (x ^ 6) * ramanujanThetaRaw x (x ^ 5) ∧
      ramanujanThetaRaw (-x) (-x ^ 2) ^ 2 =
        ramanujanThetaRaw (x ^ 3) (x ^ 3) * ramanujanThetaRaw (x ^ 2) (x ^ 4) -
          x * ramanujanThetaRaw 1 (x ^ 6) * ramanujanThetaRaw x (x ^ 5) := by
  have h₃ := norm_power x hx 3 (by decide)
  have he₃ : x * x ^ 2 = x ^ 3 := by ring
  have he₂ : x * x = x ^ 2 := by ring
  have he₄ : x ^ 2 * x ^ 2 = x ^ 4 := by ring
  have hdiv : x ^ 2 / x = x := by field_simp
  have hp := ramanujanTheta_mul_of_mul_eq (a := x) (b := x ^ 2) (c := x) (d := x ^ 2)
    hx0 (by rwa [he₃]) rfl
  rw [he₃, show x ^ 2 * x = x ^ 3 by ring, he₂, he₄,
    show x ^ 4 * x ^ 2 = x ^ 6 by ring, show x ^ 4 * x = x ^ 5 by ring,
    div_self hx0, hdiv] at hp
  have hm := ramanujanTheta_mul_of_mul_eq (a := -x) (b := -x ^ 2)
    (c := -x) (d := -x ^ 2) (neg_ne_zero.mpr hx0)
    (by simpa only [neg_mul_neg, he₃] using h₃) rfl
  simp only [neg_mul_neg, neg_sq] at hm
  rw [he₃, show x ^ 2 * x = x ^ 3 by ring, he₂, he₄,
    div_self (neg_ne_zero.mpr hx0), show -(x ^ 2) / -x = x by field_simp,
    show x ^ 2 * -(x ^ 2) * -(x ^ 2) = x ^ 6 by ring,
    show x ^ 2 * -(x ^ 2) * -x = x ^ 5 by ring] at hm
  constructor
  · simpa only [pow_two, mul_assoc] using hp
  · simpa only [pow_two, neg_mul, sub_eq_add_neg, mul_assoc] using hm

private lemma euler_relations (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    let f (k : ℕ) := P (x ^ k) (x ^ k)
    f 2 ^ 3 * f 3 ^ 6 * f 12 ^ 3 + f 1 ^ 4 * f 2 * f 3 ^ 2 * f 6 ^ 2 * f 12 ^ 3 =
        2 * f 1 ^ 2 * f 4 * f 6 ^ 9 ∧
      f 2 ^ 2 * f 3 ^ 4 * f 4 - f 1 ^ 4 * f 6 ^ 2 * f 4 =
        4 * x * f 1 * f 2 ^ 2 * f 3 * f 12 ^ 3 := by
  intro f
  obtain ⟨hp, hm⟩ := theta_square_relations x hx hx0
  rw [theta_one_two x hx] at hp
  rw [theta_euler x hx] at hm
  have ht₂ := theta_one_two (x ^ 2) (norm_power x hx 2 (by decide))
  simp only [← pow_mul] at ht₂
  norm_num only at ht₂
  rw [(theta_diagonal (x ^ 3) (norm_power x hx 3 (by decide))).2,
    ht₂,
    theta_one (x ^ 6) (norm_power x hx 6 (by decide)), theta_one_five x hx] at hp hm
  simp only [← pow_mul] at hp hm
  norm_num only at hp hm
  have hp : (f 2 * f 3 ^ 2 / (f 1 * f 6)) ^ 2 =
    f 6 ^ 5 / (f 3 ^ 2 * f 12 ^ 2) * (f 4 * f 6 ^ 2 / (f 2 * f 12)) +
      x * (2 * f 12 ^ 2 / f 6) * (f 2 ^ 2 * f 3 * f 12 / (f 1 * f 4 * f 6)) := by
    simpa only [f, pow_one] using hp
  have hm : f 1 ^ 2 =
    f 6 ^ 5 / (f 3 ^ 2 * f 12 ^ 2) * (f 4 * f 6 ^ 2 / (f 2 * f 12)) -
      x * (2 * f 12 ^ 2 / f 6) * (f 2 ^ 2 * f 3 * f 12 / (f 1 * f 4 * f 6)) := by
    simpa only [f, pow_one] using hm
  have hn (k : ℕ) (hk : k ≠ 0) : f k ≠ 0 :=
    diagonal_nonzero (x ^ k) (norm_power x hx k hk)
  have n₁ := hn 1 (by decide)
  have n₂ := hn 2 (by decide)
  have n₃ := hn 3 (by decide)
  have n₄ := hn 4 (by decide)
  have n₆ := hn 6 (by decide)
  have n₁₂ := hn 12 (by decide)
  have hsum : (f 2 * f 3 ^ 2 / (f 1 * f 6)) ^ 2 + f 1 ^ 2 =
      2 * (f 6 ^ 5 / (f 3 ^ 2 * f 12 ^ 2) * (f 4 * f 6 ^ 2 / (f 2 * f 12))) := by
    linear_combination hp + hm
  have hdiff : (f 2 * f 3 ^ 2 / (f 1 * f 6)) ^ 2 - f 1 ^ 2 =
      2 * x * (2 * f 12 ^ 2 / f 6) * (f 2 ^ 2 * f 3 * f 12 / (f 1 * f 4 * f 6)) := by
    linear_combination hp - hm
  constructor
  · field_simp at hsum
    linear_combination hsum
  · field_simp at hdiff
    linear_combination hdiff

@[expose] public section

/--
**The 3-dissection of $f_4/f_1$ for complex $q$.** Let $q$ be a complex number with $|q| < 1$,
and for $k \ge 1$ let $f_k = (q^k; q^k)_\infty = \prod_{m \ge 1} (1 - q^{km})$ be the raw
infinite q-Pochhammer product with $a = q^k$ and base $q^k$. Then

$$
\frac{f_4}{f_1} = \frac{f_{12} f_{18}^4}{f_3^3 f_{36}^2} +
q \frac{f_6^2 f_9^3 f_{36}}{f_3^4 f_{18}^2} + 2 q^2 \frac{f_6 f_{18} f_{36}}{f_3^3}.
$$

Source: Robson da Silva, *Extending Congruences for the Number of Smallest Parts in
Overpartitions with Smallest Part Even*, INTEGERS 26 (2026), Article A62, Lemma 2.
-/
public theorem qPochhammer_three_dissection_ratio_four_one (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfRaw (q ^ 4) (q ^ 4) / qPochhammerInfRaw q q =
      qPochhammerInfRaw (q ^ 12) (q ^ 12) *
          qPochhammerInfRaw (q ^ 18) (q ^ 18) ^ 4 /
        (qPochhammerInfRaw (q ^ 3) (q ^ 3) ^ 3 *
          qPochhammerInfRaw (q ^ 36) (q ^ 36) ^ 2) +
      q * qPochhammerInfRaw (q ^ 6) (q ^ 6) ^ 2 *
          qPochhammerInfRaw (q ^ 9) (q ^ 9) ^ 3 *
          qPochhammerInfRaw (q ^ 36) (q ^ 36) /
        (qPochhammerInfRaw (q ^ 3) (q ^ 3) ^ 4 *
          qPochhammerInfRaw (q ^ 18) (q ^ 18) ^ 2) +
      2 * q ^ 2 * qPochhammerInfRaw (q ^ 6) (q ^ 6) *
          qPochhammerInfRaw (q ^ 18) (q ^ 18) *
          qPochhammerInfRaw (q ^ 36) (q ^ 36) /
        qPochhammerInfRaw (q ^ 3) (q ^ 3) ^ 3 := by
  by_cases hq0 : q = 0
  · subst q
    norm_num [qPochhammerInfRaw_eq_tprod]
  let f (k : ℕ) := P (q ^ k) (q ^ k)
  have hn (k : ℕ) (hk : k ≠ 0) : f k ≠ 0 :=
    diagonal_nonzero (q ^ k) (norm_power q hq k hk)
  have n₁ := hn 1 (by decide)
  have n₂ := hn 2 (by decide)
  have n₃ := hn 3 (by decide)
  have n₄ := hn 4 (by decide)
  have n₆ := hn 6 (by decide)
  have n₉ := hn 9 (by decide)
  have n₁₂ := hn 12 (by decide)
  have n₁₈ := hn 18 (by decide)
  have n₃₆ := hn 36 (by decide)
  have hψ := ramanujanPsi_three_dissection (-q) (by simpa using hq)
  norm_num only [neg_pow] at hψ
  simp only [one_mul, neg_one_mul] at hψ
  rw [negative_diagonal q hq,
    negative_diagonal (q ^ 3) (norm_power q hq 3 (by decide)),
    negative_diagonal (q ^ 9) (norm_power q hq 9 (by decide))] at hψ
  simp only [← pow_mul] at hψ
  norm_num only at hψ
  let a := f 12 * f 18 ^ 4 / (f 3 ^ 3 * f 36 ^ 2)
  let b := f 6 ^ 2 * f 9 ^ 3 * f 36 / (f 3 ^ 4 * f 18 ^ 2)
  let c := f 6 * f 18 * f 36 / f 3 ^ 3
  let u := f 9 ^ 2 / f 18
  let v := f 3 * f 18 ^ 2 / (f 6 * f 9)
  let w := f 3 * f 12 * f 18 ^ 5 / (f 6 ^ 2 * f 9 ^ 2 * f 36 ^ 2)
  let z := f 9 * f 36 / f 18
  have hψ : f 2 ^ 2 / (f 2 ^ 3 / (f 1 * f 4)) =
      f 6 * (f 18 ^ 3 / (f 9 * f 36)) ^ 2 /
          ((f 6 ^ 3 / (f 3 * f 12)) * f 18) +
        -q * f 18 ^ 2 / (f 18 ^ 3 / (f 9 * f 36)) := by
    simpa only [f, pow_one] using hψ
  have hψ' : f 1 * f 4 / f 2 = w - q * z := by
    dsimp only [w, z]
    field_simp at hψ ⊢
    linear_combination hψ
  have hφ : f 1 ^ 2 / f 2 = u - 2 * q * v := by
    simpa only [f, u, v, pow_one, mul_div_assoc, mul_assoc] using ramanujanPhi_neg_dissection q hq
  obtain ⟨hsum, hdiff⟩ := euler_relations (q ^ 3) (norm_power q hq 3 (by decide))
    (pow_ne_zero _ hq0)
  simp only [← pow_mul] at hsum hdiff
  norm_num only at hsum hdiff
  change f 6 ^ 3 * f 9 ^ 6 * f 36 ^ 3 +
    f 3 ^ 4 * f 6 * f 9 ^ 2 * f 18 ^ 2 * f 36 ^ 3 =
      2 * f 3 ^ 2 * f 12 * f 18 ^ 9 at hsum
  change f 6 ^ 2 * f 9 ^ 4 * f 12 - f 3 ^ 4 * f 18 ^ 2 * f 12 =
    4 * q ^ 3 * f 3 * f 6 ^ 2 * f 9 * f 36 ^ 3 at hdiff
  have ha : a * u - 4 * q ^ 3 * c * v = w := by
    dsimp only [a, u, c, v, w]
    field_simp
    linear_combination hdiff
  have hb : b * u - 2 * a * v = -z := by
    dsimp only [b, u, a, v, z]
    field_simp
    linear_combination hsum
  have hc : c * u = b * v := by
    dsimp only [c, u, b, v]
    field_simp
  have hprod : (a + q * b + 2 * q ^ 2 * c) * (u - 2 * q * v) = w - q * z := by
    linear_combination ha + q * hb + 2 * q ^ 2 * hc
  suffices f 4 / f 1 = a + q * b + 2 * q ^ 2 * c by
    simpa only [f, a, b, c, pow_one, mul_div_assoc, mul_assoc] using this
  apply mul_right_cancel₀ (div_ne_zero (pow_ne_zero 2 n₁) n₂)
  calc
    f 4 / f 1 * (f 1 ^ 2 / f 2) = f 1 * f 4 / f 2 := by field_simp
    _ = (a + q * b + 2 * q ^ 2 * c) * (f 1 ^ 2 / f 2) := by rw [hφ, hψ', hprod]

end

end MetaMathlibExt
