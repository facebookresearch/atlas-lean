/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormDifference
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Gaussian norm products for `C₄ × C₄`

`c4Sq_norm_beta_gamma_eq` expresses the norms of β and γ as products of sums of two squares.
`c4Sq_norm_beta_gamma_eq_sq_sub` rewrites these products as differences of squares.
When `b₀ + b₂` and `b₁ + b₃` are both even or both odd, `c4Sq_norm_beta_gamma_two_power`
gives divisibility or the exact power of two in the product of the two norms in the four
specified congruence cases.

## References

* Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for C_4^2*,
  INTEGERS 24 (2024), Article A30, pp. 1–21, Lemma 1 (pp. 3–4), Lemma 3 (p. 4),
  Remark 2 (p. 3), and Lemma 16 (pp. 12–13). https://math.colgate.edu/~integers/y30/y30.pdf
-/

namespace MetaMathlibExt

/-- **Norms of β and γ as products of sums of two squares (C₄²).** Let $a$ be an integer-valued
function on $C_4^2 = \mathbb{Z}/4 \times \mathbb{Z}/4$, with associated integers $d_0, \dots, d_7$
and Gaussian integers $\beta$, $\gamma$, and write $\beta\bar\beta$, $\gamma\bar\gamma$ for the
norms of $\beta$ and $\gamma$. Then

$$\beta\bar\beta = \bigl((d_0 + d_2 + d_1 + d_3)^2 + (d_4 + d_6 + d_5 + d_7)^2\bigr)
\bigl((d_0 + d_2 - d_1 - d_3)^2 + (d_4 + d_6 - d_5 - d_7)^2\bigr)$$

and

$$\gamma\bar\gamma = \bigl((d_0 - d_2 - d_5 + d_7)^2 + (d_4 - d_6 + d_1 - d_3)^2\bigr)
\bigl((d_0 - d_2 + d_5 - d_7)^2 + (d_4 - d_6 - d_1 + d_3)^2\bigr).$$

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 1 (`integers-2024-A30-lem-1`). -/
public theorem c4Sq_norm_beta_gamma_eq (a : Fin 4 × Fin 4 → ℤ) :
    let d := c4SqD a
    Zsqrtd.norm (c4SqBeta a) =
        ((d 0 + d 2 + d 1 + d 3) ^ 2 + (d 4 + d 6 + d 5 + d 7) ^ 2) *
          ((d 0 + d 2 - d 1 - d 3) ^ 2 + (d 4 + d 6 - d 5 - d 7) ^ 2) ∧
      Zsqrtd.norm (c4SqGamma a) =
        ((d 0 - d 2 - d 5 + d 7) ^ 2 + (d 4 - d 6 + d 1 - d 3) ^ 2) *
          ((d 0 - d 2 + d 5 - d 7) ^ 2 + (d 4 - d 6 - d 1 + d 3) ^ 2) := by
  have factor (u v : GaussianInt) :
      u ^ 2 + v ^ 2 = (u + Zsqrtd.sqrtd * v) * (u - Zsqrtd.sqrtd * v) := by
    rw [← sq_sub_sq, mul_pow, show (Zsqrtd.sqrtd : GaussianInt) ^ 2 = -1 by decide]
    ring
  dsimp only
  constructor
  · rw [c4SqBeta, sq_sub_sq, Zsqrtd.norm_mul]
    congr 1 <;> simp [Zsqrtd.norm, c4SqAlpha] <;> ring
  · rw [c4SqGamma, factor, Zsqrtd.norm_mul]
    congr 1 <;> simp [Zsqrtd.norm, c4SqAlpha] <;> ring

/-- **Norms of β and γ as differences of squares (C₄²).** Let $a$ be an integer-valued function
on $C_4^2 = \mathbb{Z}/4 \times \mathbb{Z}/4$, with associated integers $d_0, \dots, d_7$ and
Gaussian integers $\beta$, $\gamma$, and write $\beta\bar\beta$, $\gamma\bar\gamma$ for the norms of
$\beta$ and $\gamma$. Then

$$\beta\bar\beta = \bigl((d_0 + d_2)^2 + (d_4 + d_6)^2 + (d_1 + d_3)^2 + (d_5 + d_7)^2\bigr)^2 -
4\bigl((d_0 + d_2)(d_1 + d_3) + (d_4 + d_6)(d_5 + d_7)\bigr)^2$$

and

$$\gamma\bar\gamma = \bigl((d_0 - d_2)^2 + (d_4 - d_6)^2 + (d_1 - d_3)^2 + (d_5 - d_7)^2\bigr)^2 -
4\bigl((d_0 - d_2)(d_5 - d_7) - (d_4 - d_6)(d_1 - d_3)\bigr)^2.$$

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 3 (`integers-2024-A30-lem-3`). -/
public theorem c4Sq_norm_beta_gamma_eq_sq_sub (a : Fin 4 × Fin 4 → ℤ) :
    let d := c4SqD a
    Zsqrtd.norm (c4SqBeta a) =
        ((d 0 + d 2) ^ 2 + (d 4 + d 6) ^ 2 + (d 1 + d 3) ^ 2 + (d 5 + d 7) ^ 2) ^ 2 -
          4 * ((d 0 + d 2) * (d 1 + d 3) + (d 4 + d 6) * (d 5 + d 7)) ^ 2 ∧
      Zsqrtd.norm (c4SqGamma a) =
        ((d 0 - d 2) ^ 2 + (d 4 - d 6) ^ 2 + (d 1 - d 3) ^ 2 + (d 5 - d 7) ^ 2) ^ 2 -
          4 * ((d 0 - d 2) * (d 5 - d 7) - (d 4 - d 6) * (d 1 - d 3)) ^ 2 := by
  dsimp only
  obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq a
  rw [hβ, hγ]
  constructor <;> ring

private def pairedSquareSums (u v s t : ℤ) : ℤ :=
  ((u + s) ^ 2 + (v + t) ^ 2) * ((u - s) ^ 2 + (v - t) ^ 2)

private theorem pairedSquareSums_mod_eight (u v s t : ℤ)
    (h : u + v ≡ s + t [ZMOD 2]) (hodd : u + s ≡ 1 [ZMOD 2]) :
    pairedSquareSums u v s t ≡ 4 [ZMOD 8] := by
  have oddSquares (x y : ℤ) (hx : x ≡ 1 [ZMOD 2]) (hy : y ≡ 1 [ZMOD 2]) :
      x ^ 2 + y ^ 2 ≡ 2 [ZMOD 4] := by
    simp only [Int.ModEq] at hx hy ⊢
    rw [Int.add_emod, Int.sq_emod_four, Int.sq_emod_four, hx, hy]
    rfl
  have hv : v + t ≡ 1 [ZMOD 2] := by simp only [Int.ModEq] at *; omega
  obtain ⟨k, hk⟩ := (oddSquares (u + s) (v + t) hodd hv).symm.dvd
  obtain ⟨l, hl⟩ := (oddSquares (u - s) (v - t) (by simp only [Int.ModEq] at *; omega)
    (by simp only [Int.ModEq] at *; omega)).symm.dvd
  have ha : (u + s) ^ 2 + (v + t) ^ 2 = 4 * k + 2 := by omega
  have hb : (u - s) ^ 2 + (v - t) ^ 2 = 4 * l + 2 := by omega
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(2 * k * l + k + l), ?_⟩
  rw [pairedSquareSums, ha, hb]
  ring

private theorem pairedSquareSums_eq_sixteen_mul (u v s t : ℤ)
    (h : u + v ≡ s + t [ZMOD 2]) (he : u + s ≡ 0 [ZMOD 2]) :
    pairedSquareSums u v s t = 16 *
      ((((u + s) / 2) ^ 2 + ((v + t) / 2) ^ 2) *
        (((u - s) / 2) ^ 2 + ((v - t) / 2) ^ 2)) := by
  have factor (x y : ℤ) (hx : x % 2 = 0) (hy : y % 2 = 0) :
      x ^ 2 + y ^ 2 = 4 * ((x / 2) ^ 2 + (y / 2) ^ 2) := by
    conv_lhs => rw [show x = 2 * (x / 2) by omega, show y = 2 * (y / 2) by omega]
    ring
  have hv : (v + t) % 2 = 0 := by simp only [Int.ModEq] at *; omega
  simp only [Int.ModEq] at he
  rw [pairedSquareSums, factor (u + s) (v + t) he hv,
    factor (u - s) (v - t) (by omega) (by omega)]
  ring

private def halfSquare (x : ZMod 4) : ZMod 4 := (x.val / 2 : ℕ)

private theorem cast_half_sq (x : ℤ) : (((x / 2) ^ 2 : ℤ) : ZMod 4) = halfSquare x := by
  have h : (x / 2) ^ 2 % 4 = x % 4 / 2 := by rw [Int.sq_emod_four]; omega
  have hv : (↑((x : ZMod 4).val / 2) : ℤ) = x % 4 / 2 := by
    have hval := ZMod.val_intCast (n := 4) x
    omega
  rw [halfSquare, ← Int.cast_natCast, hv]
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mpr
  simp only [Int.ModEq]
  omega

-- For odd row-pair sums and even coordinates, the quartered factors have product
-- 0 or 2 modulo 4, determined by the cross term. Only four residues are needed.
private theorem halfSquare_product : ∀ u v s t : ZMod 4,
    (u + v).val % 2 = 1 → (s + t).val % 2 = 1 → (u + s).val % 2 = 0 →
      (halfSquare (u + s) + halfSquare (v + t)) *
          (halfSquare (u - s) + halfSquare (v - t)) = u * t + v * s := by decide

private theorem pairedSquareSums_mod_sixtyFour (u v s t : ℤ)
    (hu : u + v ≡ 1 [ZMOD 2]) (hs : s + t ≡ 1 [ZMOD 2]) (he : u + s ≡ 0 [ZMOD 2]) :
    pairedSquareSums u v s t ≡ 16 * (u * t + v * s) [ZMOD 64] := by
  rw [pairedSquareSums_eq_sixteen_mul u v s t (hu.trans hs.symm) he]
  change _ ≡ _ [ZMOD 16 * 4]
  apply Int.ModEq.mul_left'
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
  have val_parity (x : ℤ) : (x : ZMod 4).val % 2 = (x % 2).toNat := by
    have hval := ZMod.val_intCast (n := 4) x
    omega
  simp only [Int.ModEq] at hu hs he
  simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, cast_half_sq] using
    halfSquare_product u v s t
      (by rw [← Int.cast_add, val_parity, hu]; decide)
      (by rw [← Int.cast_add, val_parity, hs]; decide)
      (by rw [← Int.cast_add, val_parity, he]; decide)

private theorem cross_mod_two (u v s t : ℤ)
    (hu : u + v ≡ 1 [ZMOD 2]) (hs : s + t ≡ 1 [ZMOD 2]) :
    u * t + v * s ≡ u + s [ZMOD 2] := by
  let castEq := ZMod.intCast_eq_intCast_iff
  have res : ∀ x y z w : ZMod 2, x + y = 1 → z + w = 1 → x * w + y * z = x + z := by
    decide
  exact (castEq _ _ 2).mp (by
    push_cast
    exact res u v s t (by exact_mod_cast (castEq _ _ 2).mpr hu)
      (by exact_mod_cast (castEq _ _ 2).mpr hs))

private theorem product_mod_256_of_odd_left (x y c : ℤ)
    (hx : x ≡ 4 [ZMOD 8]) (hy : y ≡ 16 * c [ZMOD 64]) (hc : c ≡ 0 [ZMOD 2]) :
    x * y ≡ 64 * c [ZMOD 256] := by
  obtain ⟨k, hk⟩ := hx.symm.dvd
  obtain ⟨l, hl⟩ := hy.symm.dvd
  obtain ⟨n, hn⟩ := Int.modEq_zero_iff_dvd.mp hc
  have hx' : x = 8 * k + 4 := by omega
  have hy' : y = 64 * l + 16 * c := by omega
  refine Int.modEq_iff_dvd.mpr ⟨-(2 * k * l + k * n + l), ?_⟩
  rw [hx', hy', hn]
  ring

private theorem product_mod_256_of_odd_cross (x y z : ℤ)
    (hx : x ≡ 64 * y [ZMOD 256]) (hy : y ≡ 0 [ZMOD 2]) (hz : z ≡ 1 [ZMOD 2]) :
    x ≡ 64 * (y * z) [ZMOD 256] := by
  obtain ⟨m, hm⟩ := Int.modEq_zero_iff_dvd.mp hy
  obtain ⟨n, hn⟩ := hz.symm.dvd
  have hz' : z = 2 * n + 1 := by omega
  refine hx.trans (Int.modEq_iff_dvd.mpr ⟨m * n, ?_⟩)
  rw [hm, hz']
  ring

private theorem exists_odd_mul_of_modEq (n p : ℤ) (h : n ≡ p [ZMOD 2 * p]) :
    ∃ k : ℤ, n = p * (2 * k + 1) := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  refine ⟨k, ?_⟩
  calc
    n = (n - p) + p := (sub_add_cancel n p).symm
    _ = (2 * p) * k + p := by rw [hk]
    _ = p * (2 * k + 1) := by ring

private theorem pairedSquareSums_mul_mod_256 (u v s t x y z w : ℤ)
    (hu : u + v ≡ 1 [ZMOD 2]) (hs : s + t ≡ 1 [ZMOD 2])
    (hx : x + y ≡ 1 [ZMOD 2]) (hz : z + w ≡ 1 [ZMOD 2])
    (hpar : (u + s) % 2 ≠ (x + z) % 2) :
    pairedSquareSums u v s t * pairedSquareSums x y z w ≡
      64 * ((u * t + v * s) * (x * w - y * z)) [ZMOD 256] := by
  have hcross₁ := cross_mod_two u v s t hu hs
  have hcross₂ := cross_mod_two x y z w hx hz
  have hsign : x * w - y * z ≡ x * w + y * z [ZMOD 2] := by
    simp only [Int.ModEq]
    omega
  by_cases he : u + s ≡ 0 [ZMOD 2]
  · have ho : x + z ≡ 1 [ZMOD 2] := by simp only [Int.ModEq] at he ⊢; omega
    have hc₁ := hcross₁.trans he
    have hc₂ := hsign.trans (hcross₂.trans ho)
    have h₁ := pairedSquareSums_mod_sixtyFour u v s t hu hs he
    have h₂ := pairedSquareSums_mod_eight x y z w (hx.trans hz.symm) ho
    rw [mul_comm (pairedSquareSums u v s t)]
    exact product_mod_256_of_odd_cross _ _ _ (product_mod_256_of_odd_left _ _ _ h₂ h₁ hc₁) hc₁ hc₂
  · have ho : u + s ≡ 1 [ZMOD 2] := by simp only [Int.ModEq] at he ⊢; omega
    have he' : x + z ≡ 0 [ZMOD 2] := by simp only [Int.ModEq] at ho ⊢; omega
    have hyz : y * z ≡ 0 [ZMOD 2] := by
      have h : y ≡ 0 [ZMOD 2] ∨ z ≡ 0 [ZMOD 2] := by
        simp only [Int.ModEq] at hx he' ⊢
        omega
      rcases h with h | h
      · simpa only [zero_mul] using h.mul_right z
      · simpa only [mul_zero] using h.mul_left y
    have hsign₄ : x * w + y * z ≡ x * w - y * z [ZMOD 4] := by
      simp only [Int.ModEq] at hyz ⊢
      omega
    have hc₁ := hcross₁.trans ho
    have hc₂ := hsign.trans (hcross₂.trans he')
    have h₁ := pairedSquareSums_mod_eight u v s t (hu.trans hs.symm) ho
    have h₂ := (pairedSquareSums_mod_sixtyFour x y z w hx hz he').trans
      (hsign₄.mul_left' (c := 16))
    rw [mul_comm (u * t + v * s)]
    exact product_mod_256_of_odd_cross _ _ _ (product_mod_256_of_odd_left _ _ _ h₁ h₂ hc₂) hc₂ hc₁

/-- **The power of $2$ in $\beta\bar\beta\gamma\bar\gamma$.** Let
$a \colon \mathbb{Z}/4 \times \mathbb{Z}/4 \to \mathbb{Z}$ have sums $b_i$, alternating sums
$c_i$, differences $d_0, \dots, d_7$ and Gaussian integers $\beta$, $\gamma$, and put
$N = \beta \bar\beta \gamma \bar\gamma$, the product of the norms of $\beta$ and $\gamma$. If
$b_0 + b_2$ and $b_1 + b_3$ are both even, then $N = 2^4 (2t + 1)$ for some integer $t$ when
$b_0 + b_1 + b_2 + b_3 \not\equiv c_0 + c_1 + c_2 + c_3 \pmod 4$, and $2^8 \mid N$ when
$b_0 + b_1 + b_2 + b_3 \equiv c_0 + c_1 + c_2 + c_3 \pmod 4$. If $b_0 + b_2$ and $b_1 + b_3$
are both odd, put
$d = \bigl((d_0 + d_2)(d_5 + d_7) + (d_4 + d_6)(d_1 + d_3)\bigr)
\bigl((d_0 - d_2)(d_1 - d_3) + (d_4 - d_6)(d_5 - d_7)\bigr)$; then $N = 2^7 (2t + 1)$ for
some integer $t$ when $d \equiv 2 \pmod 4$, and $2^8 \mid N$ when $d \equiv 0 \pmod 4$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 16 (`integers-2024-A30-lem-16`). -/
public theorem c4Sq_norm_beta_gamma_two_power (a : Fin 4 × Fin 4 → ℤ) :
    let b := c4SqB a
    let c := c4SqC a
    let e := c4SqD a
    let N := Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a)
    let d := ((e 0 + e 2) * (e 5 + e 7) + (e 4 + e 6) * (e 1 + e 3)) *
      ((e 0 - e 2) * (e 1 - e 3) + (e 4 - e 6) * (e 5 - e 7))
    (b 0 + b 2 ≡ 0 [ZMOD 2] → b 1 + b 3 ≡ 0 [ZMOD 2] →
      (¬ b 0 + b 1 + b 2 + b 3 ≡ c 0 + c 1 + c 2 + c 3 [ZMOD 4] →
          ∃ t, N = 2 ^ 4 * (2 * t + 1)) ∧
        (b 0 + b 1 + b 2 + b 3 ≡ c 0 + c 1 + c 2 + c 3 [ZMOD 4] → 2 ^ 8 ∣ N)) ∧
    (b 0 + b 2 ≡ 1 [ZMOD 2] → b 1 + b 3 ≡ 1 [ZMOD 2] →
      (d ≡ 2 [ZMOD 4] → ∃ t, N = 2 ^ 7 * (2 * t + 1)) ∧ (d ≡ 0 [ZMOD 4] → 2 ^ 8 ∣ N)) := by
  intro b c e N d
  let u := e 0 + e 2
  let v := e 4 + e 6
  let s := e 1 + e 3
  let t := e 5 + e 7
  let u' := e 0 - e 2
  let v' := e 4 - e 6
  let s' := -(e 5 - e 7)
  let t' := e 1 - e 3
  have hb₂ : b 0 + b 2 ≡ u + v [ZMOD 2] := by
    simp [b, u, v, e, c4SqB_apply, c4SqD_eq, Int.ModEq]
    omega
  have hb₃ : b 1 + b 3 ≡ s + t [ZMOD 2] := by
    simp [b, s, t, e, c4SqB_apply, c4SqD_eq, Int.ModEq]
    omega
  have hsum : b 0 + b 1 + b 2 + b 3 ≡ c 0 + c 1 + c 2 + c 3 [ZMOD 4] ↔
      v + t ≡ 0 [ZMOD 2] := by
    simp [b, c, v, t, e, c4SqB_apply, c4SqC_apply, c4SqD_eq, Int.ModEq]
    omega
  have huu : u' ≡ u [ZMOD 2] := by simp only [u', u, Int.ModEq]; omega
  have hvv : v' ≡ v [ZMOD 2] := by simp only [v', v, Int.ModEq]; omega
  have hst : s' ≡ t [ZMOD 2] := by simp only [s', t, Int.ModEq]; omega
  have hts : t' ≡ s [ZMOD 2] := by simp only [t', s, Int.ModEq]; omega
  have hN : N = pairedSquareSums u v s t * pairedSquareSums u' v' s' t' := by
    obtain ⟨hβ, hγ⟩ := c4Sq_norm_beta_gamma_eq a
    simp only [N, hβ, hγ, pairedSquareSums, u, v, s, t, u', v', s', t', e,
      sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_left_comm, add_comm]
  have hd : d = (u * t + v * s) * (u' * t' - v' * s') := by
    dsimp only [d, u, v, s, t, u', v', s', t']
    ring
  constructor
  · intro h₂ h₃
    have he := hb₂.symm.trans h₂
    have hf := hb₃.symm.trans h₃
    have he' := (huu.add hvv).trans he
    have hf' : s' + t' ≡ 0 [ZMOD 2] :=
      (hst.add hts).trans (by simpa only [add_comm t s] using hf)
    have hβγ : u' + s' ≡ u + s [ZMOD 2] := by
      have h := huu.add hst
      simp only [Int.ModEq] at he hf h ⊢
      omega
    constructor
    · intro hc
      have hp : u + s ≡ 1 [ZMOD 2] := by
        have hn := mt hsum.mpr hc
        simp only [Int.ModEq] at he hf hn ⊢
        omega
      have hβ := pairedSquareSums_mod_eight u v s t (he.trans hf.symm) hp
      have hγ := pairedSquareSums_mod_eight u' v' s' t' (he'.trans hf'.symm) (hβγ.trans hp)
      obtain ⟨k, hk⟩ := hβ.symm.dvd
      obtain ⟨l, hl⟩ := hγ.symm.dvd
      rw [hN, show pairedSquareSums u v s t = 8 * k + 4 by omega,
        show pairedSquareSums u' v' s' t' = 8 * l + 4 by omega]
      exact ⟨2 * k * l + k + l, by ring⟩
    · intro hc
      have hp : u + s ≡ 0 [ZMOD 2] := by
        have hn := hsum.mp hc
        simp only [Int.ModEq] at he hf hn ⊢
        omega
      rw [hN, show (2 : ℤ) ^ 8 = 16 * 16 by decide]
      exact mul_dvd_mul
        ⟨_, pairedSquareSums_eq_sixteen_mul _ _ _ _ (he.trans hf.symm) hp⟩
        ⟨_, pairedSquareSums_eq_sixteen_mul _ _ _ _ (he'.trans hf'.symm) (hβγ.trans hp)⟩
  · intro h₂ h₃
    have he := hb₂.symm.trans h₂
    have hf := hb₃.symm.trans h₃
    have he' := (huu.add hvv).trans he
    have hf' : s' + t' ≡ 1 [ZMOD 2] :=
      (hst.add hts).trans (by simpa only [add_comm t s] using hf)
    have hpar : (u + s) % 2 ≠ (u' + s') % 2 := by
      have hh := huu.add hst
      simp only [Int.ModEq] at hf hh
      omega
    have hres : N ≡ 64 * d [ZMOD 256] := by
      rw [hN, hd]
      exact pairedSquareSums_mul_mod_256 _ _ _ _ _ _ _ _ he hf he' hf' hpar
    constructor
    · intro hd₂
      have hr : N ≡ 128 [ZMOD 2 * 128] := hres.trans (hd₂.mul_left' (c := 64))
      exact exists_odd_mul_of_modEq _ _ hr
    · intro hd₀
      change (256 : ℤ) ∣ N
      apply Int.modEq_zero_iff_dvd.mp
      simpa only [mul_zero] using hres.trans (hd₀.mul_left' (c := 64))

end MetaMathlibExt
