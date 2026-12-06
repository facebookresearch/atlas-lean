/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Init
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.HoradamProductExchange

/-! # A product identity for two gibonacci sequences -/

namespace MetaMathlibExt

/-- **An identity for products of two gibonacci sequences.** Let
$G, H : \mathbb{Z} \to \mathbb{R}$ satisfy $G_{j+2} = G_{j+1} + G_j$ and
$H_{j+2} = H_{j+1} + H_j$ for every integer $j$. Then for all integers $k$, $r$ and $s$,
$$
5 G_k H_{k+s-r} - \left(G_{k+1} + G_{k-1}\right) \left(H_{k+s-r+1} + H_{k+s-r-1}\right)
= 2 (-1)^{k-r+1} \left(G_{r+1} + G_{r-1}\right) \left(H_{s+1} + H_{s-1}\right) +
2 (-1)^{k-r} \left(G_0 \left(H_{r+s} + H_{r+s-2}\right) +
G_1 \left(H_{r+s+1} + H_{r+s-1}\right)\right).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 19
(`jis-2024-24.6.2-prop-19`). -/
public theorem five_gibonacci_mul_sub_two_gibonacci
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (k r s : ℤ) :
    5 * G k * H (k + s - r) - (G (k + 1) + G (k - 1)) * (H (k + s - r + 1) + H (k + s - r - 1)) =
      (-1 : ℝ) ^ (k - r + 1) * 2 * (G (r + 1) + G (r - 1)) * (H (s + 1) + H (s - 1)) +
        (-1 : ℝ) ^ (k - r) * 2 *
          (G 0 * (H (r + s) + H (r + s - 2)) + G 1 * (H (r + s + 1) + H (r + s - 1))) := by
  have hg (i : ℤ) : G (i + 1) = G i + G (i - 1) := by
    simpa only [show i - 1 + 2 = i + 1 by omega, sub_add_cancel] using hG (i - 1)
  have hh (i : ℤ) : H (i + 1) = H i + H (i - 1) := by
    simpa only [show i - 1 + 2 = i + 1 by omega, sub_add_cancel] using hH (i - 1)
  let B (i : ℤ) : ℝ := 5 * G i * H (i + s - r) -
    (G i + 2 * G (i - 1)) * (H (i + s - r) + 2 * H (i + s - r - 1))
  -- Advancing both arguments of the bilinear expression reverses its sign.
  have hB (i : ℤ) : B (i + 1) = -B i := by
    dsimp only [B]
    rw [show i + 1 + s - r = i + s - r + 1 by omega]
    simp only [add_sub_cancel_right]
    rw [hg i, hh (i + s - r)]
    ring
  have hsign (i : ℤ) : (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have hstep (i : ℤ) : B (r + (i + 1)) = -B (r + i) := by
    rw [← add_assoc, hB]
  have hprop (i : ℤ) : B (r + i) = (-1 : ℝ) ^ i * B r := by
    refine Int.inductionOn' (motive := fun j ↦ B (r + j) = (-1 : ℝ) ^ j * B r) i 0
      (by simp) ?_ ?_
    · intro j _ ih
      rw [hstep, ih, hsign, neg_mul]
    · intro j _ ih
      have h := hstep (j - 1)
      have hs := hsign (j - 1)
      rw [sub_add_cancel, ih] at h
      rw [sub_add_cancel] at hs
      rw [hs] at h
      linarith only [h]
  let L (i : ℤ) : ℝ := H (i + 1) + H (i - 1)
  let seed : ℝ := G 0 * L (r + s - 1) + G 1 * L (r + s)
  have hL (i : ℤ) : L (i + 2) = L (i + 1) + L i := by
    dsimp only [L]
    have ha := hH (i + 1)
    have hb := hH (i - 1)
    rw [show i + 1 + 2 = i + 2 + 1 by omega, show i + 1 + 1 = i + 2 by omega] at ha
    rw [show i - 1 + 2 = i + 1 by omega, sub_add_cancel] at hb
    rw [show i + 2 - 1 = i + 1 by omega, show i + 1 + 1 = i + 2 by omega, add_sub_cancel_right]
    linarith only [ha, hb]
  have hex := horadam_product_exchange_identity G L 1 (-1) (by norm_num)
    (by intro i; simpa using hG i) (by intro i; simpa using hL i) s r
  simp only [neg_mul, one_mul, sub_neg_eq_add] at hex
  have hseed : seed = L s * G (r + 1) + L (s - 1) * G r := by
    dsimp only [seed]
    simpa only [add_comm] using hex.symm
  have hBr : B r = 2 * seed - 2 * (G (r + 1) + G (r - 1)) * L s := by
    rw [hseed]
    dsimp only [B, L]
    rw [show r + s - r = s by omega, hg r, sub_add_cancel,
      show s - 1 - 1 = s - 2 by omega, hh s]
    have h : H (s - 2) = H s - H (s - 1) := by
      have h' := hH (s - 2)
      rw [sub_add_cancel, show s - 2 + 1 = s - 1 by omega] at h'
      linarith only [h']
    rw [h]
    ring
  have hk := hprop (k - r)
  rw [show r + (k - r) = k by omega, hBr] at hk
  have hleft : 5 * G k * H (k + s - r) -
      (G (k + 1) + G (k - 1)) * (H (k + s - r + 1) + H (k + s - r - 1)) = B k := by
    dsimp only [B]
    rw [hg k, hh (k + s - r)]
    ring
  rw [hleft, hk, hsign]
  dsimp only [seed, L]
  rw [sub_add_cancel, show r + s - 1 - 1 = r + s - 2 by omega]
  ring

end MetaMathlibExt
