/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two irreducible factorizations of six in the real quadratic order of discriminant forty

## References

* F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
  Fall 2003, §6, exercise on p. 10.
-/

namespace MetaMathlibExt
private abbrev R := Zsqrtd 10
private lemma norm_gap (a : R) : a.norm.natAbs ≠ 2 ∧ a.norm.natAbs ≠ 3 := by
  have h : (a.norm : ZMod 5)=(a.re : ZMod 5)^2 := by
    change ((a.re*a.re-10*a.im*a.im:ℤ):ZMod 5)=_; push_cast
    rw [show (10:ZMod 5)=0 by decide]; ring
  have bad : ∀ t : ZMod 5, t^2≠2 ∧ t^2≠3 ∧ t^2≠ -2 ∧ t^2≠ -3 := by decide
  have H := bad (a.re:ZMod 5)
  have sign := Int.natAbs_eq a.norm
  constructor <;> intro hn <;> rw [hn] at sign <;> rcases sign with hs|hs <;>
    rw [hs] at h <;> norm_num at h <;> tauto

private lemma irred {z : R} (hz : z.norm.natAbs = 4 ∨ z.norm.natAbs = 6 ∨ z.norm.natAbs = 9) :
    Irreducible z := by
  refine ⟨fun hu ↦ ?_,?_⟩
  · have := Zsqrtd.norm_eq_one_iff.mpr hu; omega
  · intro a b he
    have h : z.norm.natAbs=a.norm.natAbs*b.norm.natAbs := by rw [he,Zsqrtd.norm_mul,Int.natAbs_mul]
    have ha := norm_gap a; have hb := norm_gap b
    have hpos : 0 < z.norm.natAbs := by omega
    have h₁ := Nat.le_of_dvd hpos (show a.norm.natAbs ∣ z.norm.natAbs from ⟨_,h⟩)
    have h₂ := Nat.le_of_dvd hpos
      (show b.norm.natAbs ∣ z.norm.natAbs from ⟨_,h.trans (mul_comm ..)⟩)
    rw [← Zsqrtd.norm_eq_one_iff,← Zsqrtd.norm_eq_one_iff]
    generalize a.norm.natAbs=x at *; generalize b.norm.natAbs=y at *
    have hxy : x*y=4 ∨ x*y=6 ∨ x*y=9 := by omega
    by_contra! H
    have hx : 0<x := by by_contra! hh; interval_cases x; simp_all
    have hy : 0<y := by by_contra! hh; interval_cases y; simp_all
    have hx4 : 4≤x := by omega
    have hy4 : 4≤y := by omega
    have := Nat.mul_le_mul hx4 hy4; omega

/-- **Two inequivalent irreducible factorizations of six in the square-root-ten order.**
In $R=\mathbb Z[\sqrt{10}]$, with $\theta=\sqrt{10}$, the products $2\cdot3$ and
$(2+\theta)(-2+\theta)$ both equal six. All four factors are irreducible, and neither of
the latter two is associated to two, so no permutation and unit changes identify the products.

Source: F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
§6, exercise on p. 10. -/
public theorem sqrt_ten_six_irreducible_factorizations :
    let r : Zsqrtd 10 := ⟨2,1⟩
    let s : Zsqrtd 10 := ⟨-2,1⟩
    (2:Zsqrtd 10)*3=6 ∧ r*s=6 ∧ Irreducible (2:Zsqrtd 10) ∧ Irreducible (3:Zsqrtd 10) ∧
      Irreducible r ∧ Irreducible s ∧ ¬Associated (2:Zsqrtd 10) r ∧
      ¬Associated (2:Zsqrtd 10) s := by
  have non {a : R} (ha : a.norm.natAbs=6) : ¬Associated (2:R) a := by
    intro hh; obtain ⟨c,hc⟩ := hh.dvd
    have h : (4:ℕ) ∣ 6 := ⟨c.norm.natAbs,by rw [← ha,hc,Zsqrtd.norm_mul,Int.natAbs_mul]; rfl⟩
    exact (by decide : ¬(4:ℕ) ∣ 6) h
  exact ⟨by decide +kernel,by decide +kernel,irred (Or.inl rfl),irred (Or.inr (Or.inr rfl)),
    irred (Or.inr (Or.inl rfl)),irred (Or.inr (Or.inl rfl)),non rfl,non rfl⟩

end MetaMathlibExt
