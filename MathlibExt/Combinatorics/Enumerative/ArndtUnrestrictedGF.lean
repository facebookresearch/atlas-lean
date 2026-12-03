/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ArndtRestrictedPairs

import Mathlib.Tactic.Ring

/-!
# The unrestricted Arndt generating function

An Arndt composition has positive parts and a descent from each odd-indexed part to the
next part, when it exists. Thus requiring each part to be at least one does not change the
unrestricted counts. We specialize `arndtGF_ge_mul` to this lower bound and rearrange the
factors of the resulting identity over `ℤ[y]`.

## References

- Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt Compositions
  with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer Sequences 28
  (2025), Article 25.3.6, pp. 1–20, Theorem 9, p. 10 (rational form on p. 3).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Ramirez/ramirez19.pdf
- Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions Approach*,
  INTEGERS 24 (2024), Article A35, pp. 1–18, Theorem 1, p. 3 (the original rational form).
  https://math.colgate.edu/~integers/y35/y35.pdf
-/

namespace MetaMathlibExt

open PowerSeries

/-- **Generating function of all Arndt compositions.** Let $A(x, y)$ be the formal power series
in $x$ over $\mathbb{Z}[y]$ whose coefficient of $x^n y^k$ is the number of Arndt compositions of
$n$ with $k$ parts. Then
$$A(x, y) \left((1 - x)(1 - x^2) - y^2 x^3\right) = (1 - x + xy)(1 - x^2).$$

Equivalently, $A(x, y) = (1 + xy/(1 - x)) \sum_{m \ge 0} y^{2m} x^{3m} / (x; x)_2^m$ with
$(x; x)_2 = (1 - x)(1 - x^2)$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Theorem 9 (`jis-2025-25.3.6-thm-9`). -/
public theorem arndtGF_univ_mul :
    arndtGF (fun _ => True) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) -
          PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 3) =
      (1 - PowerSeries.X + PowerSeries.C Polynomial.X * PowerSeries.X) *
        (1 - PowerSeries.X ^ 2) := by
  have hGF : arndtGF (fun i => 1 ≤ i) = arndtGF (fun _ => True) := by
    ext n : 1
    simp only [coeff_arndtGF, arndtCompositionCount_congr (S := fun i => 1 ≤ i)
      (T := fun _ => True) (fun _ hi => iff_true_intro hi)]
  have h := arndtGF_ge_mul 1 le_rfl
  rw [hGF] at h
  calc
    _ = arndtGF (fun _ => True) *
        (1 - X - X ^ 2 + X ^ 3 - X ^ (2 * 1 + 1) * C (Polynomial.X ^ 2)) := by ring
    _ = _ := h.trans (by ring)

end MetaMathlibExt
