/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.IrregularRecurrenceDivisibility
import Mathlib.Algebra.Field.ZMod

/-!
# Irregular recurrences with first term divisible by the modulus

Let `w` be a second-order integer recurrence with coefficients `a` and `b`, and let `p` be
prime with `p ∤ b` and `p ∣ w 0`. Then `w` is `p`-irregular precisely when `p ∣ w 1`.
The forward direction uses the all-or-none divisibility criterion for irregular recurrences.
For the converse, the two initial terms vanish in `ZMod p`, so the determinant vanishes.

## References

* Lawrence Somer and Michal Křížek, *Generalization of a Theorem of Vélez on Uniform
  Distribution in Second-Order Linear Recurrences*, INTEGERS 25 (2025), Article A1,
  Lemma 2.2 (i), p. 4. https://math.colgate.edu/~integers/z1/z1.pdf
* W. Carlip and L. Somer, *Bounds for frequencies of residues of regular second-order
  recurrences modulo pʳ*, in *Number Theory in Progress*, Vol. 2, de Gruyter (1999),
  pp. 691–719, p. 695, cited by Somer and Křížek for Lemma 2.2.
-/

namespace MetaMathlibExt

/-- **Lemma 2.2 (i).** If `p` is prime, `p ∤ b` and `w₀ ≡ 0 (mod p)`, then `w` is `p`-irregular iff
`w₁ ≡ 0 (mod p)`. Here `w_{n+2} = a w_{n+1} + b w_n`.

Source: Somer and Křížek, *Generalization of a Theorem of Vélez on
Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
25 (2025), Article A1, Lemma 2.2 (i) (`integers-2025-A1-lem-2-2`). -/
public theorem not_isRegularMod_iff_of_dvd_zero
    {a b : ℤ} {w : ℕ → ℤ} (hw : ∀ n : ℕ, w (n + 2) = a * w (n + 1) + b * w n) {p : ℕ} [Fact p.Prime]
        (hb : ¬ (p : ℤ) ∣ b) (h0 : (p : ℤ) ∣ w 0) :
    ¬ IsRegularMod w p ↔ (p : ℤ) ∣ w 1 := by
  constructor
  · intro hirr
    rcases dvd_all_or_not_dvd_all_of_not_isRegularMod hw hb hirr with hall | hnone
    · exact hall 1
    · exact (hnone 0 h0).elim
  · intro h1
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd (w 0) p).mpr h0
    have hone := (ZMod.intCast_zmod_eq_zero_iff_dvd (w 1) p).mpr h1
    exact not_isRegularMod_iff_cast_det_eq_zero.mpr (by simp [hzero, hone])

end MetaMathlibExt
