/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqSums
public import MathlibExt.LinearAlgebra.Matrix.CirculantDetFour
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductModSixteen
import Mathlib.Tactic.Ring

/-!
# Factorization shapes for the circulant determinant product on `C₄ × C₄`

For an integer-valued function on `C₄ × C₄` whose sums `b₀ + b₂` and `b₁ + b₃` have opposite
parity, the opposite-pair products of `b` and `c` modulo 4 determine the shapes of the two
factors of `D₄(b) D₄(c)` and whether their integer parameters have the same parity.

## References

* Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for C_4^2*,
  INTEGERS 24 (2024), Article A30, pp. 1–21, Lemma 9 (p. 8) and Remark 2 (1).
  https://math.colgate.edu/~integers/y30/y30.pdf
* Instead of rotating both vectors as in the paper, we use the signed congruence
  `circulantDetFour_mod_sixteen_signed` from
  `MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductModSixteen`.
-/

namespace MetaMathlibExt

/-- **Factorization shapes of $D_4(b) D_4(c)$.** Let
$a \colon \mathbb{Z}/4 \times \mathbb{Z}/4 \to \mathbb{Z}$ have sums $b_i$ and alternating sums
$c_i$, let $D_4$ be the $4 \times 4$ circulant determinant, and suppose
$b_0 + b_2 \not\equiv b_1 + b_3 \pmod 2$. Put $x = b_0 b_2 + b_1 b_3$, $y = c_0 c_2 + c_1 c_3$
and $D = D_4(b) D_4(c)$. If $(x, y) \equiv (0, 0)$ or $(2, 2) \pmod 4$, then
$D = (8k + 1)(8l + 1)$ for some integers $k \equiv l \pmod 2$. If
$(x, y) \equiv (0, 2)$ or $(2, 0) \pmod 4$, then $D = (8k + 1)(8l + 1)$ for some integers
$k \not\equiv l \pmod 2$. If $(x, y) \equiv (1, 1)$ or $(-1, -1) \pmod 4$, then
$D = (8k - 3)(8l - 3)$ for some integers $k \equiv l \pmod 2$. If
$(x, y) \equiv (1, -1)$ or $(-1, 1) \pmod 4$, then $D = (8k - 3)(8l - 3)$ for some integers
$k \not\equiv l \pmod 2$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 9 (`integers-2024-A30-lem-9`). -/
public theorem c4Sq_circulantDetFour_product_classes (a : Fin 4 × Fin 4 → ℤ)
    (h : ¬ c4SqB a 0 + c4SqB a 2 ≡ c4SqB a 1 + c4SqB a 3 [ZMOD 2]) :
    let x := c4SqB a 0 * c4SqB a 2 + c4SqB a 1 * c4SqB a 3
    let y := c4SqC a 0 * c4SqC a 2 + c4SqC a 1 * c4SqC a 3
    let D := circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a)
    ((x ≡ 0 [ZMOD 4] ∧ y ≡ 0 [ZMOD 4]) ∨ (x ≡ 2 [ZMOD 4] ∧ y ≡ 2 [ZMOD 4]) →
        ∃ k l : ℤ, k ≡ l [ZMOD 2] ∧ D = (8 * k + 1) * (8 * l + 1)) ∧
      ((x ≡ 0 [ZMOD 4] ∧ y ≡ 2 [ZMOD 4]) ∨ (x ≡ 2 [ZMOD 4] ∧ y ≡ 0 [ZMOD 4]) →
        ∃ k l : ℤ, ¬ k ≡ l [ZMOD 2] ∧ D = (8 * k + 1) * (8 * l + 1)) ∧
      ((x ≡ 1 [ZMOD 4] ∧ y ≡ 1 [ZMOD 4]) ∨ (x ≡ -1 [ZMOD 4] ∧ y ≡ -1 [ZMOD 4]) →
        ∃ k l : ℤ, k ≡ l [ZMOD 2] ∧ D = (8 * k - 3) * (8 * l - 3)) ∧
      ((x ≡ 1 [ZMOD 4] ∧ y ≡ -1 [ZMOD 4]) ∨ (x ≡ -1 [ZMOD 4] ∧ y ≡ 1 [ZMOD 4]) →
        ∃ k l : ℤ, ¬ k ≡ l [ZMOD 2] ∧ D = (8 * k - 3) * (8 * l - 3)) := by
  intro x y D
  let b := c4SqB a
  let c := c4SqC a
  let s := (b 0 + b 2) % 2 - (b 1 + b 3) % 2
  have hs : s ^ 2 = 1 := by
    have hne : (b 0 + b 2) % 2 ≠ (b 1 + b 3) % 2 := h
    have hsign : s = 1 ∨ s = -1 := by dsimp only [s]; omega
    rcases hsign with hsign | hsign <;> rw [hsign] <;> decide
  have hparity (i j : Fin 4) : (b i + b j) % 2 = (c i + c j) % 2 := by
    simp only [b, c, c4SqB, c4SqC]
    omega
  have hb : circulantDetFour b ≡ s * (1 - 4 * x) [ZMOD 16] :=
    circulantDetFour_mod_sixteen_signed b
  have hc : circulantDetFour c ≡ s * (1 - 4 * y) [ZMOD 16] := by
    simpa only [s, hparity 0 2, hparity 1 3] using circulantDetFour_mod_sixteen_signed c
  -- The residue modulo 4 gives the exact sign-normalized factor up to a multiple of 16.
  have factor {d z r : ℤ} (hz : z ≡ r [ZMOD 4])
      (hd : d ≡ s * (1 - 4 * z) [ZMOD 16]) :
      ∃ n : ℤ, s * d = 16 * n + (1 - 4 * r) := by
    have hn : s * d ≡ 1 - 4 * r [ZMOD 16] := calc
      s * d ≡ s * (s * (1 - 4 * z)) [ZMOD 16] := hd.mul_left s
      _ = 1 - 4 * z := by rw [← mul_assoc, ← pow_two, hs, one_mul]
      _ ≡ 1 - 4 * r [ZMOD 16] := Int.ModEq.rfl.sub (hz.mul_left' (c := 4))
    obtain ⟨n, hn⟩ := Int.modEq_iff_dvd.mp hn.symm
    exact ⟨n, by omega⟩
  -- Writing the factors as `8*k + q` leaves the parity of `k` determined by the offset.
  have factors {r t q i j : ℤ} (hx : x ≡ r [ZMOD 4]) (hy : y ≡ t [ZMOD 4])
      (hr : 1 - 4 * r = 8 * i + q) (ht : 1 - 4 * t = 8 * j + q) :
      ∃ k l : ℤ, (k ≡ l [ZMOD 2] ↔ i ≡ j [ZMOD 2]) ∧ D = (8 * k + q) * (8 * l + q) := by
    obtain ⟨m, hm⟩ := factor hx hb
    obtain ⟨n, hn⟩ := factor hy hc
    refine ⟨2 * m + i, 2 * n + j, ?_, ?_⟩
    · change (2 * m + i) % 2 = (2 * n + j) % 2 ↔ i % 2 = j % 2
      omega
    · change circulantDetFour b * circulantDetFour c = _
      calc
        _ = (s * circulantDetFour b) * (s * circulantDetFour c) := by
          rw [mul_mul_mul_comm, ← pow_two, hs, one_mul]
        _ = _ := by rw [hm, hn, hr, ht]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
  · simpa only [iff_true_intro (Int.ModEq.rfl : (0 : ℤ) ≡ 0 [ZMOD 2]), iff_true] using
      factors (q := 1) (i := 0) (j := 0) hx hy (by decide) (by decide)
  · simpa only [iff_true_intro (Int.ModEq.rfl : (-1 : ℤ) ≡ -1 [ZMOD 2]), iff_true] using
      factors (q := 1) (i := -1) (j := -1) hx hy (by decide) (by decide)
  · simpa only [iff_false_intro (by decide : ¬ (0 : ℤ) ≡ -1 [ZMOD 2]), iff_false] using
      factors (q := 1) (i := 0) (j := -1) hx hy (by decide) (by decide)
  · simpa only [iff_false_intro (by decide : ¬ (-1 : ℤ) ≡ 0 [ZMOD 2]), iff_false] using
      factors (q := 1) (i := -1) (j := 0) hx hy (by decide) (by decide)
  · simpa only [iff_true_intro (Int.ModEq.rfl : (0 : ℤ) ≡ 0 [ZMOD 2]), iff_true,
      sub_eq_add_neg] using factors (q := -3) (i := 0) (j := 0) hx hy (by decide) (by decide)
  · simpa only [iff_true_intro (Int.ModEq.rfl : (1 : ℤ) ≡ 1 [ZMOD 2]), iff_true,
      sub_eq_add_neg] using factors (q := -3) (i := 1) (j := 1) hx hy (by decide) (by decide)
  · simpa only [iff_false_intro (by decide : ¬ (0 : ℤ) ≡ 1 [ZMOD 2]), iff_false,
      sub_eq_add_neg] using factors (q := -3) (i := 0) (j := 1) hx hy (by decide) (by decide)
  · simpa only [iff_false_intro (by decide : ¬ (1 : ℤ) ≡ 0 [ZMOD 2]), iff_false,
      sub_eq_add_neg] using factors (q := -3) (i := 1) (j := 0) hx hy (by decide) (by decide)

end MetaMathlibExt
