/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Init
import Mathlib.Tactic.Ring

/-! # Product exchange for Horadam sequences

The second-order recurrence propagates the identity in both directions, without requiring
any hypotheses on the roots of its characteristic polynomial.
-/

namespace MetaMathlibExt

/-- **Product exchange identity for two Horadam sequences.** Let $P$, $Q$ be real numbers with
$Q \neq 0$, and let $W, Z \colon \mathbb{Z} \to \mathbb{R}$ satisfy
$W_{j+2} = P W_{j+1} - Q W_j$ and $Z_{j+2} = P Z_{j+1} - Q Z_j$ for every integer $j$. Then for
all integers $r$, $k$,
$$Z_r W_{k+1} - Q Z_{r-1} W_k = W_1 Z_{k+r} - Q W_0 Z_{k+r-1}.$$

The paper states this for $Q < 0$; the identity holds for every $Q \neq 0$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 48
(`jis-2024-24.6.2-prop-48`). -/
public theorem horadam_product_exchange_identity
    (W Z : ℤ → ℝ) (P Q : ℝ) (hQ : Q ≠ 0)
    (hW : ∀ j : ℤ, W (j + 2) = P * W (j + 1) - Q * W j)
    (hZ : ∀ j : ℤ, Z (j + 2) = P * Z (j + 1) - Q * Z j) (r k : ℤ) :
    Z r * W (k + 1) - Q * Z (r - 1) * W k = W 1 * Z (k + r) - Q * W 0 * Z (k + r - 1) := by
  let D (j : ℤ) := Z r * W (j + 1) - Q * Z (r - 1) * W j -
    (W 1 * Z (j + r) - Q * W 0 * Z (j + r - 1))
  have hD (j : ℤ) : D (j + 2) = P * D (j + 1) - Q * D j := by
    have hW' : W (j + 2 + 1) = P * W (j + 1 + 1) - Q * W (j + 1) := by
      simpa only [show j + 1 + 2 = j + 2 + 1 by omega] using hW (j + 1)
    have hZ₀ : Z (j + 2 + r - 1) = P * Z (j + 1 + r - 1) - Q * Z (j + r - 1) := by
      simpa only [show j + r - 1 + 2 = j + 2 + r - 1 by omega,
        show j + r - 1 + 1 = j + 1 + r - 1 by omega] using hZ (j + r - 1)
    have hZ₁ : Z (j + 2 + r) = P * Z (j + 1 + r) - Q * Z (j + r) := by
      simpa only [show j + r + 2 = j + 2 + r by omega,
        show j + r + 1 = j + 1 + r by omega] using hZ (j + r)
    simp only [D, hW', hW j, show j + 1 + 1 = j + 2 by omega, hZ₀, hZ₁]
    ring
  have hD₀ : D 0 = 0 := by
    simp only [D, zero_add]
    ring
  have hD₁ : D 1 = 0 := by
    have hZ' : Z (1 + r) = P * Z r - Q * Z (r - 1) := by
      simpa only [show r - 1 + 2 = 1 + r by omega, show r - 1 + 1 = r by omega] using hZ (r - 1)
    have hW₂ : W 2 = P * W 1 - Q * W 0 := by simpa only [zero_add] using hW 0
    simp only [D, show (1 : ℤ) + 1 = 2 by decide, hW₂, hZ',
      show 1 + r - 1 = r by omega]
    ring
  -- The same adjacent pair of zeros propagates forward and backward.
  have hzero (j : ℤ) : D j = 0 ∧ D (j + 1) = 0 := by
    refine Int.inductionOn' (motive := fun i ↦ D i = 0 ∧ D (i + 1) = 0) j 0
      ⟨hD₀, hD₁⟩ ?_ ?_
    · intro i _ ih
      refine ⟨ih.2, ?_⟩
      simpa only [show i + 1 + 1 = i + 2 by omega, ih.1, ih.2, mul_zero, sub_self] using hD i
    · intro i _ ih
      have h := hD (i - 1)
      rw [show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega,
        ih.1, ih.2, mul_zero, zero_sub] at h
      exact ⟨(mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left hQ,
        by simpa only [sub_add_cancel] using ih.1⟩
  exact sub_eq_zero.mp (hzero k).1

/-!
## Companion Lucas multiplier

If $Q \ne 0$, let $W$ and $V$ satisfy the real Horadam recurrence at every integer index,
with $V_0 = 2$ and $V_1 = P$. The product exchange identity and one recurrence step for $W$
then give the companion Lucas multiplier formula, without hypotheses on the roots.

## References

* Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of Integer Sequences
  27 (2024), Article 24.6.2, pp. 1–57, Proposition 48, equation (185) (p. 52), and
  Proposition 49, equation (203) (p. 55).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Adegoke/adegoke12.pdf
* F. T. Howard, *The Sum of the Squares of Two Generalized Fibonacci Numbers*, The Fibonacci
  Quarterly 41 (2003), pp. 80–84, Theorem 3.1 (p. 82), cited by Adegoke for equation (203).
  https://www.fq.math.ca/Scanned/41-1/howard.pdf
-/

/-- **Companion Lucas sequence identity for Horadam sequences.** Let $P$, $Q$ be real numbers
with $Q \neq 0$. Let $W \colon \mathbb{Z} \to \mathbb{R}$ satisfy $W_{j+2} = P W_{j+1} - Q W_j$
for every integer $j$, and let $V \colon \mathbb{Z} \to \mathbb{R}$ (the companion Lucas sequence)
satisfy the same recurrence with $V_0 = 2$ and $V_1 = P$. Then for all integers $k$, $r$,
$$V_r W_{k+1} - Q V_{r-1} W_k = W_{k+r+1} - Q W_{k+r-1}.$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 49
(`jis-2024-24.6.2-prop-49`). -/
public theorem horadam_companion_lucas_mul_identity
    (V W : ℤ → ℝ) (P Q : ℝ) (hQ : Q ≠ 0)
    (hV : ∀ j : ℤ, V (j + 2) = P * V (j + 1) - Q * V j) (hV0 : V 0 = 2) (hV1 : V 1 = P)
    (hW : ∀ j : ℤ, W (j + 2) = P * W (j + 1) - Q * W j) (k r : ℤ) :
    V r * W (k + 1) - Q * V (r - 1) * W k = W (k + r + 1) - Q * W (k + r - 1) := by
  -- Exchange the roles of the two sequences to expose the companion seeds on the right.
  have h := horadam_product_exchange_identity V W P Q hQ hV hW (k + 1) (r - 1)
  simp only [sub_add_cancel, add_sub_cancel_right, hV0, hV1,
    show r - 1 + (k + 1) = k + r by omega] at h
  have hstep : W (k + r + 1) = P * W (k + r) - Q * W (k + r - 1) := by
    simpa only [show k + r - 1 + 2 = k + r + 1 by omega, sub_add_cancel] using hW (k + r - 1)
  rw [hstep]
  convert h using 1 <;> ring

end MetaMathlibExt
