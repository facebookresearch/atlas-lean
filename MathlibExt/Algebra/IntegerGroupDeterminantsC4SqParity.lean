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

/-!
# The group determinant of `C₄ × C₄` modulo two

For every integer-valued function on `C₄ × C₄`, its group determinant, both four-by-four
circulant factors and both Gaussian norms reduce to the sum of the coefficients modulo two.
The determinant calculation uses Frobenius on the commuting translation matrices, rather
than the complex factorization. The two signs in the convention for the matrix entries give
transposed matrices, whose determinants are equal.

## References

* Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for $C_4^2$*,
  INTEGERS 24 (2024), Article A30, pp. 1–21, Lemmas 2 and 3, p. 4.
  https://math.colgate.edu/~integers/y30/y30.pdf#page=4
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
    simp [c4SqB, Fin.sum_univ_succ]
    abel
  have hB : ((circulantDetFour (c4SqB a) : ℤ) : ZMod 2) = s := by
    rw [circulantDetFour, cast_det_circulant (G := Fin 4) (by decide)]
  have hC : ((circulantDetFour (c4SqC a) : ℤ) : ZMod 2) = s := by
    rw [circulantDetFour, cast_det_circulant (G := Fin 4) (by decide)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [c4SqB, c4SqC, ZModModule.sub_eq_add]
  let d := c4SqD a
  let t : ZMod 2 := ((d 0 : ZMod 2) + d 2 + ((d 4 : ZMod 2) + d 6)) +
    ((d 1 : ZMod 2) + d 3 + ((d 5 : ZMod 2) + d 7))
  have ht : t = s := by
    have h₀₂ : (d 0 : ZMod 2) + d 2 + ((d 4 : ZMod 2) + d 6) =
        (c4SqB a 0 : ZMod 2) + c4SqB a 2 := by
      rw [add_add_add_comm]
      simp [d, c4SqD, c4SqB, ZModModule.sub_eq_add]
    have h₁₃ : (d 1 : ZMod 2) + d 3 + ((d 5 : ZMod 2) + d 7) =
        (c4SqB a 1 : ZMod 2) + c4SqB a 3 := by
      rw [add_add_add_comm]
      simp [d, c4SqD, c4SqB, ZModModule.sub_eq_add]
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

end MetaMathlibExt
