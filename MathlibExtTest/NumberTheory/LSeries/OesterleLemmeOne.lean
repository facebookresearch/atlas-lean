/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleLemmeOne

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleLemmeOne`. -/

open MetaMathlibExt MetaMathlibExt.OesterleFundamentalIdentity

namespace OesterleLemmeOneTest

#check @oesterle_lemme_one

/-- A split prime below `U` is at least `(d/4)^{1/h}`, the form used for `P_U(d)`. -/
example {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    (hd : 4 < D.natAbs) {p : ℕ} (hp : p.Prime) (hχ : kroneckerSym D p = 1)
    (hpU : (p : ℝ) < oesterleU D.natAbs (gaussClassNumber D)) :
    ((D.natAbs : ℝ) / 4) ^ (1 / (gaussClassNumber D : ℝ)) ≤ p ∧
      ∀ q : ℕ, q.Prime → (q : ℝ) < oesterleU D.natAbs (gaussClassNumber D) →
        kroneckerSym D q = 1 → q = p :=
  ⟨(oesterle_lemme_one hD hd).2.1 p hp hχ, fun q hq hqU hχq =>
    (oesterle_lemme_one hD hd).1 q p hq hp hqU.le hpU.le hχq hχ⟩

#check @oesterle_lemme_one_part_one

/-- Two split primes below `U` are equal, by part 1 of Oesterlé's Lemme 1. -/
example {D : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant D)
    (hd : 4 < D.natAbs) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpU : (p : ℝ) ≤ oesterleU D.natAbs (gaussClassNumber D))
    (hqU : (q : ℝ) ≤ oesterleU D.natAbs (gaussClassNumber D))
    (hχp : kroneckerSym D p = 1) (hχq : kroneckerSym D q = 1) : p = q :=
  oesterle_lemme_one_part_one hD hd ⟨hp, hpU, hχp⟩ ⟨hq, hqU, hχq⟩

end OesterleLemmeOneTest
