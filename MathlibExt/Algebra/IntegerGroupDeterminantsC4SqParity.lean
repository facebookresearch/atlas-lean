/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormDifference
public import MathlibExt.LinearAlgebra.Matrix.CirculantDetFour
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Tactic.Abel
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormProduct
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductClasses
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqDCrossTermsModFour
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductTwoPower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The group determinant of `C₄ × C₄` modulo two

For every integer-valued function on `C₄ × C₄`, its group determinant, both four-by-four
circulant factors and both Gaussian norms reduce to the sum of the coefficients modulo two.
The determinant calculation uses Frobenius on the commuting translation matrices, rather
than the complex factorization. The two signs in the convention for the matrix entries give
transposed matrices, whose determinants are equal.

When both opposite-pair row sums are odd and the determinant and Gaussian norm products
have exact powers of two 8 and 7 respectively, their full product has the form
`2^15 * p * (2*m + 1)` for a positive prime `p` congruent to 5 modulo 8.

## References

* Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for $C_4^2$*,
  INTEGERS 24 (2024), Article A30, pp. 1–21, Lemmas 2 and 3, p. 4.
  https://math.colgate.edu/~integers/y30/y30.pdf#page=4
* The same article, Lemma 19 (pp. 15–16), using Corollaries 1 and 3,
  Remark 2, and Lemmas 3, 5, 15 and 16 (pp. 2–13). We apply Corollary 3 through
  `GaussianInt.exists_norm_eq_mul_of_modEq_neg_three` in
  `MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductClasses`.
  https://math.colgate.edu/~integers/y30/y30.pdf
* Naoya Yamaguchi and Yuka Yamaguchi,
  *Generalized Dedekind’s theorem and its application to integer group determinants*,
  Journal of the Mathematical Society of Japan 76 (4) (2024), pp. 1123–1138,
  Theorem 1.1 (the source of the factorization in Corollary 1).
-/

namespace MetaMathlibExt

open Matrix

section

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

-- Multiplying weighted translations adds their shifts and multiplies their weights.
private theorem circulant_single_mul (g h : G) (x y : ZMod 2) :
    circulant (Pi.single g x) * circulant (Pi.single h y) =
      circulant (Pi.single (g + h) (x * y)) := by
  rw [circulant_mul, circulant_inj]
  funext i
  simp only [mulVec, dotProduct, circulant_apply]
  rw [Finset.sum_eq_single h]
  · simp [Pi.single_apply, sub_eq_iff_eq_add, ite_mul]
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

-- In characteristic two the fourth power of the circulant is a scalar matrix.
private theorem cast_det_circulant (hG : ∀ g : G, 4 • g = 0) (v : G → ℤ) :
    ((circulant v).det : ZMod 2) = ∑ g, (v g : ZMod 2) := by
  let w (g : G) : ZMod 2 := v g
  let T (g : G) := circulant (Pi.single g (w g))
  have hsum : circulant w = ∑ g, T g := by
    ext i j
    simp [T, Matrix.sum_apply, Pi.single_apply]
  have hcomm (g h : G) : Commute (T g) (T h) := circulant_mul_comm _ _
  have hpow (s : Finset G) : (∑ g ∈ s, T g) ^ (2 ^ 2) = ∑ g ∈ s, T g ^ (2 ^ 2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert g s hg ih =>
      rw [Finset.sum_insert hg, Finset.sum_insert hg,
        add_pow_char_pow_of_commute 2 2 (Commute.sum_right s T _ (fun h _ => hcomm g h)), ih]
  have hT (g : G) : T g ^ (2 ^ 2) = w g • (1 : Matrix G G (ZMod 2)) := by
    have hg : (g + g) + (g + g) = 0 := by
      simpa only [two_nsmul, smul_smul] using
        (show 2 • (2 • g) = 0 by rw [smul_smul]; exact hG g)
    have hw : w g * w g = w g := by simpa only [pow_two] using ZMod.pow_card (w g)
    have hs : T g ^ 2 = circulant (Pi.single (g + g) (w g)) := by
      simpa only [T, pow_two, hw] using circulant_single_mul g g (w g) (w g)
    change T g ^ (2 * 2) = _
    rw [pow_mul, hs, pow_two, circulant_single_mul, hg, hw, circulant_single,
      smul_one_eq_diagonal, scalar_apply]
  have hm : (circulant w) ^ (2 ^ 2) = (∑ g, w g) • (1 : Matrix G G (ZMod 2)) := by
    rw [hsum, hpow, Finset.sum_congr rfl (fun g _ => hT g), Finset.sum_smul]
  have hc : (0 : ℕ) < Fintype.card G := Fintype.card_pos
  have hcard (x : ZMod 2) : x ^ Fintype.card G = x := by
    have hx : x = 0 ∨ x = 1 := by
      revert x
      decide
    rcases hx with rfl | rfl
    · exact zero_pow hc.ne'
    · exact one_pow _
  calc
    ((circulant v).det : ZMod 2) = (circulant w).det := by
      rw [Int.cast_det, map_circulant]
    _ = ∑ g, w g := by
      simpa only [det_pow, ZMod.pow_card_pow, det_smul, det_one, mul_one, hcard] using
        congrArg Matrix.det hm

end

/-- **The group determinant of $C_4^2$ modulo $2$.**
Let $a \colon \mathbb{Z}/4 \times \mathbb{Z}/4 \to \mathbb{Z}$. For $0 \le i \le 3$ let
$b_i = a(i, 0) + a(i, 2) + a(i, 1) + a(i, 3)$, $c_i = a(i, 0) + a(i, 2) - a(i, 1) - a(i, 3)$
and $\alpha_i = (a(i, 0) - a(i, 2)) + (a(i, 1) - a(i, 3))\sqrt{-1} \in \mathbb{Z}[\sqrt{-1}]$,
and let $\beta = (\alpha_0 + \alpha_2)^2 - (\alpha_1 + \alpha_3)^2$ and
$\gamma = (\alpha_0 - \alpha_2)^2 + (\alpha_1 - \alpha_3)^2$, with complex conjugates $\bar\beta$
and $\bar\gamma$. Let $D_4(x_0, x_1, x_2, x_3)$ be the determinant of the $4 \times 4$
circulant matrix with first row $(x_0, x_1, x_2, x_3)$.
Then the group determinant $D_{4 \times 4}(a) = \det\bigl(a(h - g)\bigr)_{g, h}$, with $g, h$
ranging over $\mathbb{Z}/4 \times \mathbb{Z}/4$, satisfies
$D_{4 \times 4}(a) \equiv D_4(b) \equiv D_4(c) \equiv \beta\bar\beta \equiv \gamma\bar\gamma
\pmod 2$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 2 (`integers-2024-A30-lem-2`). -/
public theorem c4Sq_groupDet_congr_mod_two (a : Fin 4 × Fin 4 → ℤ) :
    (circulant a).det ≡ circulantDetFour (c4SqB a) [ZMOD 2] ∧
      circulantDetFour (c4SqB a) ≡ circulantDetFour (c4SqC a) [ZMOD 2] ∧
      circulantDetFour (c4SqC a) ≡ Zsqrtd.norm (c4SqBeta a) [ZMOD 2] ∧
      Zsqrtd.norm (c4SqBeta a) ≡ Zsqrtd.norm (c4SqGamma a) [ZMOD 2] := by
  let s : ZMod 2 := ∑ i : Fin 4, (c4SqB a i : ZMod 2)
  have hA : ((circulant a).det : ZMod 2) = s := by
    rw [cast_det_circulant (by decide), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [c4SqB_apply, Fin.sum_univ_succ]
    abel
  have cast_det_four (v : Fin 4 → ℤ) : ((circulantDetFour v : ℤ) : ZMod 2) =
      ∑ i : Fin 4, (v i : ZMod 2) := by
    have hv : ![v 0, v 1, v 2, v 3] = v := by
      funext i
      fin_cases i <;> rfl
    rw [← hv, circulantDetFour_eq]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Int.cast_mul, Int.cast_add,
      Int.cast_sub, Int.cast_pow, ZMod.pow_card, ZModModule.sub_eq_add]
    rw [← sq, ZMod.pow_card]
    change (v 0 : ZMod 2) + v 2 + ((v 1 : ZMod 2) + v 3) =
      (v 0 : ZMod 2) + ((v 1 : ZMod 2) + ((v 2 : ZMod 2) + v 3))
    rw [add_assoc (v 0 : ZMod 2), add_left_comm (v 2 : ZMod 2) (v 1 : ZMod 2)]
  have hB : ((circulantDetFour (c4SqB a) : ℤ) : ZMod 2) = s := cast_det_four _
  have hC : ((circulantDetFour (c4SqC a) : ℤ) : ZMod 2) = s := by
    rw [cast_det_four]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c4SqB_apply, c4SqC_apply, Int.cast_add, Int.cast_sub, ZModModule.sub_eq_add]
  let d := c4SqD a
  let t : ZMod 2 := ((d 0 : ZMod 2) + d 2 + ((d 4 : ZMod 2) + d 6)) +
    ((d 1 : ZMod 2) + d 3 + ((d 5 : ZMod 2) + d 7))
  have ht : t = s := by
    have h₀₂ : (d 0 : ZMod 2) + d 2 + ((d 4 : ZMod 2) + d 6) =
        (c4SqB a 0 : ZMod 2) + c4SqB a 2 := by
      rw [add_add_add_comm]
      simp [d, c4SqD_eq, c4SqB_apply, ZModModule.sub_eq_add]
      abel
    have h₁₃ : (d 1 : ZMod 2) + d 3 + ((d 5 : ZMod 2) + d 7) =
        (c4SqB a 1 : ZMod 2) + c4SqB a 3 := by
      rw [add_add_add_comm]
      simp [d, c4SqD_eq, c4SqB_apply, ZModModule.sub_eq_add]
      abel
    dsimp only [t, s]
    rw [h₀₂, h₁₃]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rw [add_add_add_comm, add_assoc]
    rfl
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq_sq_sub a
  have hFour : (4 : ZMod 2) = 0 := by decide
  have hBeta : ((c4SqBeta a).norm : ZMod 2) = t := by
    rw [hβ]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_ofNat, hFour,
      zero_mul, sub_zero, ZMod.pow_card, t, d, add_assoc]
  have hGamma : ((c4SqGamma a).norm : ZMod 2) = t := by
    rw [hγ]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_ofNat, hFour,
      zero_mul, ZMod.pow_card, ZModModule.sub_eq_add, add_zero, t, d, add_assoc]
  exact ⟨(ZMod.intCast_eq_intCast_iff _ _ 2).mp (hA.trans hB.symm),
    (ZMod.intCast_eq_intCast_iff _ _ 2).mp (hB.trans hC.symm),
    (ZMod.intCast_eq_intCast_iff _ _ 2).mp (hC.trans (hBeta.trans ht).symm),
    (ZMod.intCast_eq_intCast_iff _ _ 2).mp (hBeta.trans hGamma.symm)⟩

private theorem odd_sq_mod_eight {x : ℤ} (hx : x ≡ 1 [ZMOD 2]) : x ^ 2 ≡ 1 [ZMOD 8] :=
  (Int.modEq_iff_dvd.mpr (Int.eight_dvd_sq_sub_one_of_odd (Int.odd_iff.mpr hx))).symm

-- Corollary 3 applies to the half-sum and half-difference of the two odd entries.
private theorem exists_prime_dvd_sq_sum_of_odd_mul {x y : ℤ}
    (hx : x ≡ 1 [ZMOD 2]) (hy : y ≡ 1 [ZMOD 2])
    (h : x * y ≡ 3 [ZMOD 8] ∨ x * y ≡ -3 [ZMOD 8]) :
    ∃ l : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧ 8 * l - 3 ∣ x ^ 2 + y ^ 2 := by
  have hs : (x * y) ^ 2 ≡ 9 [ZMOD 16] := by
    rcases h with h | h
    · obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp h.symm
      rw [hk]
      exact Int.modEq_iff_dvd.mpr ⟨-3 * k - 4 * k ^ 2, by ring⟩
    · obtain ⟨k, hk⟩ := Int.modEq_iff_add_fac.mp h.symm
      rw [hk]
      exact Int.modEq_iff_dvd.mpr ⟨3 * k - 4 * k ^ 2, by ring⟩
  obtain ⟨i, hi⟩ := Int.modEq_iff_add_fac.mp (odd_sq_mod_eight hx).symm
  obtain ⟨j, hj⟩ := Int.modEq_iff_add_fac.mp (odd_sq_mod_eight hy).symm
  have hsum : x ^ 2 + y ^ 2 ≡ 10 [ZMOD 16] := calc
    _ ≡ (x * y) ^ 2 + 1 [ZMOD 16] := by
      rw [mul_pow, hi, hj]
      exact Int.modEq_iff_dvd.mpr ⟨4 * i * j, by ring⟩
    _ ≡ 10 [ZMOD 16] := hs.add_right 1
  let z : GaussianInt := ⟨(x + y) / 2, (x - y) / 2⟩
  have hr : 2 * z.re = x + y := by
    simp only [z, Int.ModEq] at hx hy ⊢
    omega
  have hm : 2 * z.im = x - y := by
    simp only [z, Int.ModEq] at hx hy ⊢
    omega
  have hnorm : 2 * z.norm = x ^ 2 + y ^ 2 := by
    have hh : 4 * z.norm = 2 * (x ^ 2 + y ^ 2) := calc
      _ = (2 * z.re) ^ 2 + (2 * z.im) ^ 2 := by simp only [Zsqrtd.norm_def]; ring
      _ = _ := by rw [hr, hm]; ring
    omega
  have hz : z.norm ≡ -3 [ZMOD 8] := by
    apply Int.ModEq.mul_left_cancel' (c := 2) (by decide)
    rw [hnorm]
    exact hsum.trans (by decide)
  obtain ⟨k, l, hl, hk⟩ := z.exists_norm_eq_mul_of_modEq_neg_three hz
  exact ⟨l, hl, ⟨2 * (8 * k + 1), by rw [← hnorm, hk]; ring⟩⟩

private theorem exists_prime_dvd_det_of_cross (v : Fin 4 → ℤ)
    (h₀ : v 0 + v 2 ≡ 1 [ZMOD 2]) (h₁ : v 1 + v 3 ≡ 1 [ZMOD 2])
    (h : ((v 0 + v 2) * (v 1 + v 3) ≡ 3 [ZMOD 8]) ∨
      ((v 0 + v 2) * (v 1 + v 3) ≡ -3 [ZMOD 8]))
    (hc : (v 0 * v 3 + v 2 * v 1 ≡ 0 [ZMOD 4]) ∨
      (v 0 * v 1 + v 2 * v 3 ≡ 0 [ZMOD 4])) :
    ∃ l : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧ 8 * l - 3 ∣ circulantDetFour v := by
  let x := v 0 - v 2
  let y := v 1 - v 3
  have hx : x ≡ 1 [ZMOD 2] := by simp only [x, Int.ModEq] at h₀ ⊢; omega
  have hy : y ≡ 1 [ZMOD 2] := by simp only [y, Int.ModEq] at h₁ ⊢; omega
  have hr : x * y ≡ 3 [ZMOD 8] ∨ x * y ≡ -3 [ZMOD 8] := by
    rcases hc with hc | hc
    · have hh : x * y ≡ (v 0 + v 2) * (v 1 + v 3) [ZMOD 8] := calc
        _ = (v 0 + v 2) * (v 1 + v 3) - 2 * (v 0 * v 3 + v 2 * v 1) := by
          dsimp only [x, y]; ring
        _ ≡ (v 0 + v 2) * (v 1 + v 3) [ZMOD 8] := by
          rw [show (8 : ℤ) = 2 * 4 by decide]
          simpa only [mul_zero, sub_zero] using
            (Int.ModEq.rfl.sub (hc.mul_left' (c := 2)))
      exact h.elim (fun h => Or.inl (hh.trans h)) (fun h => Or.inr (hh.trans h))
    · have hh : x * y ≡ -((v 0 + v 2) * (v 1 + v 3)) [ZMOD 8] := calc
        _ = -((v 0 + v 2) * (v 1 + v 3)) + 2 * (v 0 * v 1 + v 2 * v 3) := by
          dsimp only [x, y]; ring
        _ ≡ -((v 0 + v 2) * (v 1 + v 3)) [ZMOD 8] := by
          rw [show (8 : ℤ) = 2 * 4 by decide]
          simpa only [mul_zero, add_zero] using
            (Int.ModEq.rfl.add (hc.mul_left' (c := 2)))
      exact h.elim (fun h => Or.inr (hh.trans h.neg))
        (fun h => Or.inl (hh.trans (by simpa only [neg_neg] using h.neg)))
  obtain ⟨l, hl, hd⟩ := exists_prime_dvd_sq_sum_of_odd_mul hx hy hr
  have hv : ![v 0, v 1, v 2, v 3] = v := by
    funext i
    fin_cases i <;> rfl
  refine ⟨l, hl, ?_⟩
  rw [← hv, circulantDetFour_eq]
  exact dvd_mul_of_dvd_right hd _

private theorem sq_mod_thirtyTwo_of_mod_four {x : ℤ} (h : x ≡ 2 [ZMOD 4]) :
    x ^ 2 ≡ 4 [ZMOD 32] := by
  obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp h.symm
  have hodd : 2 * k + 1 ≡ 1 [ZMOD 2] := by simp only [Int.ModEq]; omega
  rw [show (2 + 4 * k) ^ 2 = 4 * (2 * k + 1) ^ 2 by ring]
  change _ ≡ 4 [ZMOD 4 * 8]
  simpa only [mul_one] using (odd_sq_mod_eight hodd).mul_left' (c := 4)

private theorem sq_sum_mod_four_of_pair_parity {u v s t : ℤ}
    (huv : u + v ≡ 1 [ZMOD 2]) (hst : s + t ≡ 1 [ZMOD 2]) :
    u ^ 2 + v ^ 2 + s ^ 2 + t ^ 2 ≡ 2 [ZMOD 4] := by
  have hu := Int.sq_emod_four u
  have hv := Int.sq_emod_four v
  have hs := Int.sq_emod_four s
  have ht := Int.sq_emod_four t
  simp only [Int.ModEq] at huv hst ⊢
  omega

-- A norm congruent to -12 modulo 32 is the norm of twice a Gaussian integer.
private theorem exists_prime_dvd_norm_of_mod_thirtyTwo (z : GaussianInt)
    (hz : z.norm ≡ -12 [ZMOD 32]) :
    ∃ l : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧ 8 * l - 3 ∣ z.norm := by
  have hnorm : z.norm = z.re ^ 2 + z.im ^ 2 := by simp only [Zsqrtd.norm_def]; ring
  have hzero : z.re ^ 2 + z.im ^ 2 ≡ 0 [ZMOD 4] := by
    rw [← hnorm]
    exact (hz.of_dvd (by decide : (4 : ℤ) ∣ 32)).trans (by decide)
  have hre := Int.sq_emod_four z.re
  have him := Int.sq_emod_four z.im
  obtain ⟨r, hr⟩ : 2 ∣ z.re := Int.dvd_iff_emod_eq_zero.mpr (by
    simp only [Int.ModEq] at hzero
    omega)
  obtain ⟨i, hi⟩ : 2 ∣ z.im := Int.dvd_iff_emod_eq_zero.mpr (by
    simp only [Int.ModEq] at hzero
    omega)
  let w : GaussianInt := ⟨r, i⟩
  have hw : z.norm = 4 * w.norm := by rw [hnorm, hr, hi]; simp only [w, Zsqrtd.norm_def]; ring
  have hres : w.norm ≡ -3 [ZMOD 8] := by
    apply Int.ModEq.mul_left_cancel' (c := 4) (by decide)
    rw [← hw]
    exact hz
  obtain ⟨k, l, hl, hk⟩ := w.exists_norm_eq_mul_of_modEq_neg_three hres
  exact ⟨l, hl, ⟨4 * (8 * k + 1), by rw [hw, hk]; ring⟩⟩

-- An even factor of a product congruent to 2 modulo 4 is itself 2 modulo 4.
private theorem mod_four_of_even_factor {x y : ℤ} (hx : x ≡ 0 [ZMOD 2])
    (h : x * y ≡ 2 [ZMOD 4]) : x ≡ 2 [ZMOD 4] := by
  by_contra hn
  have h0 : x ≡ 0 [ZMOD 4] := by simp only [Int.ModEq] at hx hn ⊢; omega
  have h' : x * y ≡ 0 [ZMOD 4] := by simpa only [zero_mul] using h0.mul_right y
  exact (by decide : ¬ (2 : ℤ) ≡ 0 [ZMOD 4]) (h.symm.trans h')

-- The two choices of crossing have complementary correction terms. Once the
-- corresponding pair sum is even, either vanishing correction forces the other to vanish.
private theorem first_correction_zero {x m₁ m₂ : ℤ} (hx : x ≡ 0 [ZMOD 2])
    (h : m₁ + m₂ = 2 * x) (hm : m₁ ≡ 0 [ZMOD 4] ∨ m₂ ≡ 0 [ZMOD 4]) :
    m₁ ≡ 0 [ZMOD 4] := by
  rcases hm with hm | hm
  · exact hm
  · simp only [Int.ModEq] at hx hm ⊢
    omega

private theorem exists_prime_dvd_norm_product_of_cross (a : Fin 4 × Fin 4 → ℤ)
    (h₀ : c4SqB a 0 + c4SqB a 2 ≡ 1 [ZMOD 2]) (h₁ : c4SqB a 1 + c4SqB a 3 ≡ 1 [ZMOD 2])
    (hN : ∃ t, (c4SqBeta a).norm * (c4SqGamma a).norm = 2 ^ 7 * (2 * t + 1)) :
    let b := c4SqB a
    let c := c4SqC a
    ((b 0 * b 3 + b 2 * b 1 ≡ 2 [ZMOD 4] ∧ c 0 * c 3 + c 2 * c 1 ≡ 2 [ZMOD 4]) ∨
      (b 0 * b 1 + b 2 * b 3 ≡ 2 [ZMOD 4] ∧ c 0 * c 1 + c 2 * c 3 ≡ 2 [ZMOD 4])) →
    ∃ l : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧
      8 * l - 3 ∣ (c4SqBeta a).norm * (c4SqGamma a).norm := by
  intro b c hcross
  let d := c4SqD a
  let u := d 0 + d 2
  let v := d 4 + d 6
  let s := d 1 + d 3
  let t := d 5 + d 7
  let u' := d 0 - d 2
  let v' := d 4 - d 6
  let s' := d 1 - d 3
  let t' := d 5 - d 7
  let X := u * t + v * s
  let Y := u' * s' + v' * t'
  let L := u * s + v * t
  let M := u' * t' - v' * s'
  let M₁ := 2 * (d 0 * d 7 + d 2 * d 5 + d 4 * d 3 + d 6 * d 1)
  let M₂ := 2 * (d 0 * d 5 + d 2 * d 7 + d 4 * d 1 + d 6 * d 3)
  let L₁ := 2 * (d 0 * d 3 + d 2 * d 1 + d 4 * d 7 + d 6 * d 5)
  let L₂ := 2 * (d 0 * d 1 + d 2 * d 3 + d 4 * d 5 + d 6 * d 7)
  have huv : u + v ≡ 1 [ZMOD 2] := by
    simp [u, v, d, c4SqD_eq, c4SqB_apply, Int.ModEq] at h₀ ⊢
    omega
  have hst : s + t ≡ 1 [ZMOD 2] := by
    simp [s, t, d, c4SqD_eq, c4SqB_apply, Int.ModEq] at h₁ ⊢
    omega
  have sub_mod (x y : ℤ) : x - y ≡ x + y [ZMOD 2] := by simp only [Int.ModEq]; omega
  have hu : u' ≡ u [ZMOD 2] := sub_mod _ _
  have hv : v' ≡ v [ZMOD 2] := sub_mod _ _
  have hs : s' ≡ s [ZMOD 2] := sub_mod _ _
  have ht : t' ≡ t [ZMOD 2] := sub_mod _ _
  have hYL : Y ≡ L [ZMOD 2] := (hu.mul hs).add (hv.mul ht)
  have hXY : X + Y ≡ 1 [ZMOD 2] := calc
    _ ≡ X + L [ZMOD 2] := hYL.add_left X
    _ = (u + v) * (s + t) := by dsimp only [X, L]; ring
    _ ≡ 1 [ZMOD 2] := huv.mul hst
  have hcase : X ≡ 0 [ZMOD 2] ∨ Y ≡ 0 [ZMOD 2] := by
    simp only [Int.ModEq] at hXY ⊢
    omega
  have hXY₂ : X * Y ≡ 2 [ZMOD 4] := by
    have he : X * Y ≡ 0 [ZMOD 2] := by
      rcases hcase with hx | hy
      · simpa only [zero_mul] using hx.mul_right Y
      · simpa only [mul_zero] using hy.mul_left X
    by_contra hn
    have hzero : X * Y ≡ 0 [ZMOD 4] := by simp only [Int.ModEq] at he hn ⊢; omega
    obtain ⟨k, hk⟩ := ((c4Sq_norm_beta_gamma_two_power a).2 h₀ h₁).2 hzero
    obtain ⟨j, hj⟩ := hN
    norm_num at hk hj
    omega
  have corrections : (M₁ ≡ 0 [ZMOD 4] ∨ M₂ ≡ 0 [ZMOD 4]) ∧
      (L₁ ≡ 0 [ZMOD 4] ∨ L₂ ≡ 0 [ZMOD 4]) := by
    obtain ⟨_, hM₁, hL₁, hM₂, hL₂⟩ := c4SqD_cross_terms_mod_four a
    rcases hcross with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · change M₁ ≡ b 0 * b 3 + b 2 * b 1 - c 0 * c 3 - c 2 * c 1 [ZMOD 4] at hM₁
      change L₁ ≡ b 0 * b 3 + b 2 * b 1 + c 0 * c 3 + c 2 * c 1 [ZMOD 4] at hL₁
      simp only [Int.ModEq] at hb hc hM₁ hL₁ ⊢
      exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
    · change M₂ ≡ b 0 * b 1 + b 2 * b 3 - c 0 * c 1 - c 2 * c 3 [ZMOD 4] at hM₂
      change L₂ ≡ b 0 * b 1 + b 2 * b 3 + c 0 * c 1 + c 2 * c 3 [ZMOD 4] at hL₂
      simp only [Int.ModEq] at hb hc hM₂ hL₂ ⊢
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq_sq_sub a
  rcases hcase with hx | hy
  · -- The even crossing factor is X; the norm of γ detects it.
    have hx₂ := mod_four_of_even_factor hx hXY₂
    have hX : X ≡ u + s [ZMOD 2] := calc
      _ ≡ u * (s + t) + (u + v) * s [ZMOD 2] :=
        Int.modEq_iff_dvd.mpr ⟨u * s, by dsimp only [X]; ring⟩
      _ ≡ u + s [ZMOD 2] := by
        simpa only [mul_one, one_mul] using (hst.mul_left u).add (huv.mul_right s)
    have hvs : v * s ≡ 0 [ZMOD 2] := by
      by_cases hv₀ : v ≡ 0 [ZMOD 2]
      · simpa only [zero_mul] using hv₀.mul_right s
      · have hs₀ : s ≡ 0 [ZMOD 2] := by
          simp only [Int.ModEq] at hv₀ hx hX huv ⊢
          omega
        simpa only [mul_zero] using hs₀.mul_left v
    have hM₁ := first_correction_zero hx
      (show M₁ + M₂ = 2 * X by dsimp only [M₁, M₂, X, u, v, s, t]; ring) corrections.1
    obtain ⟨k, hk⟩ := Int.modEq_zero_iff_dvd.mp hvs
    have hrel : M ≡ X + M₁ [ZMOD 4] := by
      refine Int.modEq_iff_dvd.mpr ⟨k + d 0 * d 7 + d 2 * d 5, ?_⟩
      calc
        X + M₁ - M = 2 * (v * s) + 4 * (d 0 * d 7 + d 2 * d 5) := by
          dsimp only [X, M₁, M, u, v, s, t, u', v', s', t']; ring
        _ = _ := by rw [hk]; ring
    have hM : M ≡ 2 [ZMOD 4] := hrel.trans (by simpa only [add_zero] using hx₂.add hM₁)
    have hsquares := sq_sum_mod_four_of_pair_parity ((hu.add hv).trans huv) ((hs.add ht).trans hst)
    have hn : (c4SqGamma a).norm ≡ -12 [ZMOD 32] := by
      change (c4SqGamma a).norm =
        (u' ^ 2 + v' ^ 2 + s' ^ 2 + t' ^ 2) ^ 2 - 4 * M ^ 2 at hγ
      rw [hγ]
      exact ((sq_mod_thirtyTwo_of_mod_four hsquares).sub
        ((sq_mod_thirtyTwo_of_mod_four hM).mul_left 4)).trans (by decide)
    obtain ⟨l, hl, hd⟩ := exists_prime_dvd_norm_of_mod_thirtyTwo _ hn
    exact ⟨l, hl, dvd_mul_of_dvd_right hd _⟩
  · -- The even crossing factor is Y; the norm of β detects it.
    have hyx : Y * X ≡ 2 [ZMOD 4] := by rwa [mul_comm Y X]
    have hy₂ := mod_four_of_even_factor hy hyx
    have hL₁ := first_correction_zero (hYL.symm.trans hy)
      (show L₁ + L₂ = 2 * L by dsimp only [L₁, L₂, L, u, v, s, t]; ring) corrections.2
    have hrel : L = Y + L₁ := by dsimp only [L, Y, L₁, u, v, s, t, u', v', s', t']; ring
    have hL : L ≡ 2 [ZMOD 4] := by
      rw [hrel]
      simpa only [add_zero] using hy₂.add hL₁
    have hn : (c4SqBeta a).norm ≡ -12 [ZMOD 32] := by
      change (c4SqBeta a).norm = (u ^ 2 + v ^ 2 + s ^ 2 + t ^ 2) ^ 2 - 4 * L ^ 2 at hβ
      rw [hβ]
      exact ((sq_mod_thirtyTwo_of_mod_four (sq_sum_mod_four_of_pair_parity huv hst)).sub
        ((sq_mod_thirtyTwo_of_mod_four hL).mul_left 4)).trans (by decide)
    obtain ⟨l, hl, hd⟩ := exists_prime_dvd_norm_of_mod_thirtyTwo _ hn
    exact ⟨l, hl, dvd_mul_of_dvd_left hd _⟩

/-- **A prime factor $p \equiv 5 \pmod 8$ of $D_4(b) D_4(c) \beta\bar\beta \gamma\bar\gamma$.**
Let $a \colon \mathbb{Z}/4 \times \mathbb{Z}/4 \to \mathbb{Z}$. For $0 \le i \le 3$ let
$b_i = a(i, 0) + a(i, 2) + a(i, 1) + a(i, 3)$, $c_i = a(i, 0) + a(i, 2) - a(i, 1) - a(i, 3)$
and $\alpha_i = (a(i, 0) - a(i, 2)) + (a(i, 1) - a(i, 3))\sqrt{-1} \in \mathbb{Z}[\sqrt{-1}]$,
and let $\beta = (\alpha_0 + \alpha_2)^2 - (\alpha_1 + \alpha_3)^2$ and
$\gamma = (\alpha_0 - \alpha_2)^2 + (\alpha_1 - \alpha_3)^2$, with complex conjugates $\bar\beta$
and $\bar\gamma$. Let $D_4(x_0, x_1, x_2, x_3)$ be the determinant of the $4 \times 4$
circulant matrix with first row $(x_0, x_1, x_2, x_3)$.
Let $P$ be the set of positive primes $p \equiv 5 \pmod 8$. Suppose that $b_0 + b_2$ and
$b_1 + b_3$ are odd, that $D_4(b) D_4(c) = 2^8 (2t + 1)$ for some integer $t$, and that
$\beta\bar\beta \gamma\bar\gamma = 2^7 (2t' + 1)$ for some integer $t'$. Then there are $p \in P$
and $m \in \mathbb{Z}$ with $D_4(b) D_4(c) \beta\bar\beta \gamma\bar\gamma = 2^{15} p (2m + 1)$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 19 (`integers-2024-A30-lem-19`). -/
public theorem c4Sq_groupDet_factors_prime_factor (a : Fin 4 × Fin 4 → ℤ)
    (h₀ : c4SqB a 0 + c4SqB a 2 ≡ 1 [ZMOD 2]) (h₁ : c4SqB a 1 + c4SqB a 3 ≡ 1 [ZMOD 2])
    (hD : ∃ t, circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a) = 2 ^ 8 * (2 * t + 1))
    (hN : ∃ t, Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a) = 2 ^ 7 * (2 * t + 1)) :
    ∃ p ∈ primesFiveModEight, ∃ m : ℤ,
      circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a) *
        (Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a)) = 2 ^ 15 * p * (2 * m + 1) := by
  let b := c4SqB a
  let c := c4SqC a
  let D := circulantDetFour b * circulantDetFour c
  let N := (c4SqBeta a).norm * (c4SqGamma a).norm
  have hbc (i : Fin 4) : b i ≡ c i [ZMOD 2] := by
    simp only [b, c, c4SqB_apply, c4SqC_apply, Int.ModEq]
    omega
  have hc₀ : c 0 + c 2 ≡ 1 [ZMOD 2] := ((hbc 0).add (hbc 2)).symm.trans h₀
  have hc₁ : c 1 + c 3 ≡ 1 [ZMOD 2] := ((hbc 1).add (hbc 3)).symm.trans h₁
  have hres := (c4Sq_circulantDetFour_product_two_power a).2.2.2 h₀ h₁
  have hsmall := hres.2
  have hpm : ((b 0 + b 2) * (b 1 + b 3) ≡ 3 [ZMOD 8] ∨
      (b 0 + b 2) * (b 1 + b 3) ≡ -3 [ZMOD 8]) ∧
      ((c 0 + c 2) * (c 1 + c 3) ≡ 3 [ZMOD 8] ∨
        (c 0 + c 2) * (c 1 + c 3) ≡ -3 [ZMOD 8]) := by
    by_contra hn
    obtain ⟨k, hk⟩ := hsmall hn
    obtain ⟨j, hj⟩ := hD
    norm_num at hk hj
    omega
  -- Exactly one of the two crossings is even, and it is the same one for b and c.
  have cross_parity (v : Fin 4 → ℤ) (hv₀ : v 0 + v 2 ≡ 1 [ZMOD 2])
      (hv₁ : v 1 + v 3 ≡ 1 [ZMOD 2]) :
      (v 0 * v 3 + v 2 * v 1) + (v 0 * v 1 + v 2 * v 3) ≡ 1 [ZMOD 2] := by
    convert hv₀.mul hv₁ using 1 <;> ring
  have hcross0 := ((hbc 0).mul (hbc 3)).add ((hbc 2).mul (hbc 1))
  have hbpar := cross_parity b h₀ h₁
  have hcpar := cross_parity c hc₀ hc₁
  have hcase :
      ((b 0 * b 3 + b 2 * b 1 ≡ 0 [ZMOD 4]) ∨ (b 0 * b 1 + b 2 * b 3 ≡ 0 [ZMOD 4])) ∨
      ((c 0 * c 3 + c 2 * c 1 ≡ 0 [ZMOD 4]) ∨ (c 0 * c 1 + c 2 * c 3 ≡ 0 [ZMOD 4])) ∨
      ((b 0 * b 3 + b 2 * b 1 ≡ 2 [ZMOD 4] ∧ c 0 * c 3 + c 2 * c 1 ≡ 2 [ZMOD 4]) ∨
        (b 0 * b 1 + b 2 * b 3 ≡ 2 [ZMOD 4] ∧ c 0 * c 1 + c 2 * c 3 ≡ 2 [ZMOD 4])) := by
    simp only [Int.ModEq] at hcross0 hbpar hcpar ⊢
    omega
  obtain ⟨l, hl, hd⟩ : ∃ l : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧ 8 * l - 3 ∣ D * N := by
    rcases hcase with hb | hc | hcross
    · obtain ⟨l, hl, hd⟩ := exists_prime_dvd_det_of_cross b h₀ h₁ hpm.1 hb
      exact ⟨l, hl, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _⟩
    · obtain ⟨l, hl, hd⟩ := exists_prime_dvd_det_of_cross c hc₀ hc₁ hpm.2 hc
      exact ⟨l, hl, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _⟩
    · obtain ⟨l, hl, hd⟩ := exists_prime_dvd_norm_product_of_cross a h₀ h₁ hN hcross
      exact ⟨l, hl, dvd_mul_of_dvd_right hd _⟩
  let p := 8 * l - 3
  obtain ⟨t, ht⟩ := hD
  obtain ⟨s, hs⟩ := hN
  have hfull : D * N = 2 ^ 15 * ((2 * t + 1) * (2 * s + 1)) := by
    rw [show D = 2 ^ 8 * (2 * t + 1) from ht, show N = 2 ^ 7 * (2 * s + 1) from hs]
    ring
  have hcop : IsCoprime (2 : ℤ) p := ⟨2 - 4 * l, 1, by dsimp only [p]; ring⟩
  have hd' : p ∣ (2 * t + 1) * (2 * s + 1) := hcop.pow_left.symm.dvd_of_dvd_mul_left
    (show p ∣ 2 ^ 15 * ((2 * t + 1) * (2 * s + 1)) from hfull ▸ hd)
  obtain ⟨q, hq⟩ := hd'
  have ht' : Odd (2 * t + 1) := ⟨t, rfl⟩
  have hs' : Odd (2 * s + 1) := ⟨s, rfl⟩
  have hodd : Odd q := (Int.odd_mul.mp (hq ▸ ht'.mul hs')).2
  obtain ⟨m, hm⟩ := hodd
  refine ⟨p, hl, m, ?_⟩
  change D * N = _
  rw [hfull, hq, hm]
  ring

end MetaMathlibExt
