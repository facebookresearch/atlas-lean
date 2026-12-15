/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Farey
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The Farey triangle parametrizes ordered edges

Normalize a Bézout solution $bc-ad=1$ by taking $0\le a<b$. The second numerator then lies
between one and its denominator, so the closed unit interval supplies one representative
without periodic shifts.

## References

* F. P. Boca, R. N. Gologan and A. Zaharescu, *On the index of Farey sequences*, §1, p. 1,
  [arXiv:math/0201044v3](https://arxiv.org/abs/math/0201044v3).
-/

namespace Farey

/-- **Ordered Farey denominators.** Two positive integers $b,d\le n$ occur, in this order,
as the denominators of a unique consecutive pair in $F_n$ if and only if they are coprime
and $b+d>n$.

Source: F. P. Boca, R. N. Gologan and A. Zaharescu, *On the index of Farey sequences*, §1,
p. 1, denominator correspondence, [arXiv:math/0201044v3](https://arxiv.org/abs/math/0201044v3);
we include both endpoints rather than extending the sequence periodically. -/
public theorem unique_neighbor_den_pair {n b d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hbn : b ≤ n) (hdn : d ≤ n) :
    (∃! t : ℚ × ℚ, IsFareyNeighbor n t.1 t.2 ∧ t.1.den = b ∧ t.2.den = d) ↔
      b.Coprime d ∧ n < b + d := by
  constructor
  · rintro ⟨⟨x,y⟩,⟨he,rfl,rfl⟩,_⟩
    have hc : IsCoprime (x.den : ℤ) (y.den : ℤ) := ⟨y.num, -x.num, by
      linear_combination he.det_eq_one⟩
    exact ⟨by simpa [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Nat.Coprime] using hc,
      neighbor_den_sum_gt n x y he⟩
  · rintro ⟨hcop,hsum⟩
    have hbz : (0 : ℤ) < b := by exact_mod_cast hb
    have hdz : (0 : ℤ) < d := by exact_mod_cast hd
    obtain ⟨u,v,hbez⟩ := hcop.isCoprime
    let a : ℤ := (-v) % (b : ℤ)
    let c : ℤ := u - ((-v) / (b : ℤ)) * d
    have ha0 : 0 ≤ a := Int.emod_nonneg _ hbz.ne'
    have hab : a < b := Int.emod_lt_of_pos _ hbz
    have he : c * (b : ℤ) = a * d + 1 := by
      dsimp [a,c]; linear_combination hbez - (d : ℤ) * (Int.emod_add_mul_ediv (-v) (b : ℤ))
    have hc0 : 0 < c := by
      by_contra! h
      nlinarith [mul_nonneg ha0 hdz.le, mul_nonpos_of_nonpos_of_nonneg h hbz.le]
    have hcd : c ≤ d := by
      by_contra! hh
      nlinarith [Int.mul_le_mul_of_nonneg_right (show a + 1 ≤ b by omega) hdz.le,
        Int.mul_le_mul_of_nonneg_right (show (d : ℤ)+1 ≤ c by omega) hbz.le]
    have hxa : IsCoprime a (b : ℤ) := ⟨-d,c,by linear_combination he⟩
    have hyc : IsCoprime c (d : ℤ) := ⟨b,-a,by linear_combination he⟩
    let x : ℚ := ⟨a,b,hb.ne', by
      simpa [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Nat.Coprime] using hxa⟩
    let y : ℚ := ⟨c,d,hd.ne', by
      simpa [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Nat.Coprime] using hyc⟩
    have hxy : IsFareyNeighbor n x y := det_one_and_sum_gt_imp_neighbor _ _ _
      ((mem_fareyFinset_iff _ _).mpr ⟨Rat.num_nonneg.mp ha0,Rat.num_le_denom_iff.mp hab.le,hbn⟩)
      ((mem_fareyFinset_iff _ _).mpr ⟨Rat.num_nonneg.mp hc0.le,Rat.num_le_denom_iff.mp hcd,hdn⟩)
      he hsum
    refine ⟨⟨x,y⟩, ⟨hxy,rfl,rfl⟩, ?_⟩
    rintro ⟨X,Y⟩ ⟨hXY,hX,hY⟩
    change X.den = b at hX; change Y.den = d at hY
    have hD := hXY.det_eq_one
    change Y.num * (X.den : ℤ) = X.num * Y.den + 1 at hD
    rw [hX,hY] at hD
    have hX0 := Rat.num_nonneg.mpr ((mem_fareyFinset_iff n X).mp hXY.1).1
    have hXlt := Rat.num_lt_denom_iff.mpr (hXY.2.2.1.trans_le
      ((mem_fareyFinset_iff n Y).mp hXY.2.1).2.1)
    rw [hX] at hXlt
    have H : X.num - a = (X.num * c - a * Y.num) * b := by
      linear_combination a * hD - X.num * he
    have hnum : X.num = a := by
      have hh : X.num ≡ a [ZMOD (b : ℤ)] := Int.modEq_iff_dvd.mpr (by
        exact ⟨-(X.num*c-a*Y.num), by linear_combination -H⟩)
      exact (Int.emod_eq_of_lt hX0 hXlt).symm.trans (hh.eq.trans (Int.emod_eq_of_lt ha0 hab))
    have hc' : Y.num = c := by
      apply mul_right_cancel₀ hbz.ne'; rw [hD,he,hnum]
    exact Prod.ext (Rat.ext hnum hX) (Rat.ext hc' hY)

end Farey
