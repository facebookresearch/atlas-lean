/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarHoeffdingExtremalSetNcardLe
import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelSupport
import Mathlib.Tactic.Linarith

/-!
# Level counts of nonextremal lunar products

For base-$b$ lunar numbers $h = f \otimes g$ of degree at most $n$, if $h$ is not
$d$-Hoeffding extremal, the level-$i$ count of $h$ is at most the sum of the two factor
counts plus $d$ for $1 \le i \le b - 1$. The two deviation bounds use different centers:
$(b-i)n/b$ for the product and $(b-i)(n+1)/b$ for the factors. No assumption of a
nontrivial factorization is needed.

## References

* Benjamin Baily, Justine Dell, Henry L. Fleischmann, Faye Jackson, Ethan Pesikoff,
  Steven J. Miller and Luke Reifenberg, *Indecomposability Over the Max-Min Semiring*,
  Journal of Integer Sequences 28 (2025), Article 25.2.7, pp. 1–12, §2, Lemma 25, p. 8.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Jackson/jackson5.html

The proof uses ATLAS's bounded-factor definition with the two-sided deviations of Definition 23,
equations (3) and (4) (p. 7). In particular, the absolute value in equation (4) gives the
needed lower bound on the sum of the factor level counts when the product is not extremal.
-/

namespace MetaMathlibExt

/-- **Level counts of a product that is not Hoeffding extremal.** Let $b$ and $n$ be natural
numbers, $d$ a real number and $f, g, h$ lunar numbers of base $b$ and degree at most $n$ with
$h = f \otimes g$ under the max-min product. For a natural number $i$ write $|f_i|$, $|g_i|$ and
$|h_i|$ for the numbers of digits of $f$, $g$ and $h$ that are at least $i$. If $h$ is not in the
set $\mathcal{H}_b^n(d)$ of $d$-Hoeffding extremal lunar numbers of base $b$ and degree at most
$n$, then $|h_i| \le |f_i| + |g_i| + d$ for every $i$ with $1 \le i \le b - 1$.

The source also assumes that $h$ lies in the set $\Sigma_b^n$ of decomposable lunar numbers of
base $b$ and degree at most $n$, which is not needed, and prints $|b_i|$ for $|g_i|$.

Source: Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg, *Indecomposability
Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025), Article 25.2.7,
Lemma 25 (`jis-2025-25.2.7-lem-25`). -/
public theorem lunarLevelCount_le_of_not_mem_lunarHoeffdingExtremalSet {b n : ℕ} {d : ℝ}
    {f g h : Fin (n + 1) → Fin b} (hfg : maxMinMul (digitSeq f) (digitSeq g) = digitSeq h)
    (hH : h ∉ lunarHoeffdingExtremalSet b n d) {i : ℕ} (hi : 1 ≤ i) (hib : i ≤ b - 1) :
    (lunarLevelCount i h : ℝ) ≤ lunarLevelCount i f + lunarLevelCount i g + d := by
  obtain ⟨hproduct, hfactors⟩ := not_mem_lunarHoeffdingExtremalSet_iff.mp hH i hi hib
  have hibReal : (i : ℝ) ≤ b := by exact_mod_cast hib.trans (Nat.sub_le b 1)
  have hcenters : ((b : ℝ) - i) * n / b ≤ ((b : ℝ) - i) * (n + 1) / b :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sub_nonneg.mpr hibReal))
      (Nat.cast_nonneg b)
  linarith [(abs_le.mp hproduct).2, (abs_le.mp (hfactors f g hfg)).1]

end MetaMathlibExt
