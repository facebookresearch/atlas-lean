/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Combinatorics.Enumerative.ColoredCompositionsDyckPolygons
import Mathlib.Algebra.Field.Rat
import MathlibExt.Combinatorics.Enumerative.ColoredDyckPathPartialBell

/-!
# Colored compositions and colored Dyck paths

For $1 \le k \le n$ and any sequence of nonnegative color counts, multiplying the count of
colored compositions of $n$ into $k$ parts by $\binom{n}{k-1}$ gives $k$ times the count of
colored Dyck paths of semilength $n$ with $k$ peaks. Both counts are multiples of the same
partial Bell polynomial; the binomial factorial identity matches their prefactors.

## References

* Juan B. Gil, Emma G. Hoover, and Jessica A. Shearer, *Bijections Between Colored
  Compositions, Dyck Paths, and Polygon Partitions*, Journal of Integer Sequences 27 (2024),
  [Article 24.5.2](https://cs.uwaterloo.ca/journals/JIS/VOL27/Gil/gil44.pdf), pp. 1–13,
  Theorem 4 (p. 3). We use the paper's algebraic derivation from Propositions 1 and 2 (p. 2).
* V. E. Hoggatt and D. A. Lind, *Fibonacci and binomial properties of weighted compositions*,
  Journal of Combinatorial Theory 4 (1968), pp. 121–124, the formula cited in Proposition 1.
* Toufik Mansour and Yidong Sun, *Dyck Paths and partial Bell polynomials*, Australasian Journal
  of Combinatorics 42 (2008), pp. 285–297, Theorem 2.2 (p. 288), cited in Proposition 2.
* The closed forms are `coloredCompositionCount_eq_partialBell` in
  `MathlibExt.Combinatorics.Enumerative.ColoredCompositionPartialBell` and
  `coloredDyckPathCount_eq_partialBell` in
  `MathlibExt.Combinatorics.Enumerative.ColoredDyckPathPartialBell`.
-/

namespace MetaMathlibExt

/-- **Colored compositions and colored Dyck paths.** Let $\gamma = (\gamma_1, \gamma_2, \dots)$
be a sequence of natural numbers. Let $c_{n,k}(\gamma)$ be the number of compositions of $n$ with
$k$ parts in which each part $j$ carries one of $\gamma_j$ colors, and let $d_{n,k}(\gamma)$ be the
number of Dyck paths of semilength $n$ with $k$ peaks in which each block $UD^j$, formed by a peak
and the maximal run of $D$ steps starting at its $D$, carries one of $\gamma_j$ colors. For all
natural numbers $n$ and $k$ with $1 \le k \le n$,
$$\binom{n}{k-1} c_{n,k}(\gamma) = k \, d_{n,k}(\gamma).$$

Source: Gil, Hoover, and Shearer, *Bijections Between Colored Compositions, Dyck
Paths, and Polygon Partitions*, Journal of Integer Sequences 27 (2024), Article
24.5.2, Theorem 4 (`jis-2024-24.5.2-thm-4`). -/
public theorem choose_mul_coloredCompositionCount_eq (γ : ℕ → ℕ) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    n.choose (k - 1) * coloredCompositionCount γ n k = k * coloredDyckPathCount γ n k := by
  have hn : 1 ≤ n := hk.trans hkn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have ht : t ≤ n := by omega
  have hfactorial : n.choose t * (t + 1).factorial * (n + 1 - (t + 1)).factorial =
      (t + 1) * n.factorial := by
    rw [Nat.factorial_succ, Nat.add_sub_add_right, ← Nat.choose_mul_factorial_mul_factorial ht]
    ac_rfl
  have hscale : (n.choose t : ℚ) * (((t + 1).factorial : ℚ) / n.factorial) =
      ((t + 1 : ℕ) : ℚ) * (1 / ((n + 1 - (t + 1)).factorial : ℚ)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one, div_eq_div_iff
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    exact_mod_cast hfactorial
  suffices h : (n.choose t : ℚ) * coloredCompositionCount γ n (t + 1) =
      ((t + 1 : ℕ) : ℚ) * coloredDyckPathCount γ n (t + 1) by
    exact_mod_cast h
  rw [coloredCompositionCount_eq_partialBell γ hn, coloredDyckPathCount_eq_partialBell γ hn]
  simp only [← mul_assoc, hscale]

end MetaMathlibExt
