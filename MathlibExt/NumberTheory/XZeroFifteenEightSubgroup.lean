/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# An explicit rational subgroup of order eight on the level-fifteen curve

## References

* Andrew Sutherland, MIT 18.783, Fall 2025, Lecture 25, proof of Theorem 25.6.
-/

namespace WeierstrassCurve.Affine
private abbrev W : Affine ℚ := ⟨1,1,1,-10,-10⟩
private noncomputable def cyc {G : Type*} [AddCommGroup G] (n : ℕ) (P : G) (h : n • P = 0) :
    ZMod n →+ G := ZMod.lift n ⟨zmultiplesHom G P,by simpa using h⟩
private lemma cyc_val {G : Type*} [AddCommGroup G] (n : ℕ) [NeZero n] (P : G) (h : n • P = 0)
    (i : ZMod n) : cyc n P h i=i.val • P := by
  have e := ZMod.lift_coe n (⟨zmultiplesHom G P,by simpa using h⟩ : {f : ℤ →+ G // f n=0})
    (i.val:ℤ)
  change cyc n P h ((i.val:ℤ):ZMod n)=(i.val:ℤ) • P at e
  rw [Int.cast_natCast,ZMod.natCast_zmod_val] at e; simpa only [natCast_zsmul] using e

/-- **An explicit order-eight rational subgroup on the level-fifteen modular curve.**
On the rational curve $y^2+xy+y=x^3+x^2-10x-10$, let $P=(-2,3)$ and $T=(-1,0)$.
The double of $P$ is $(3,-2)$, and $P,T$ give an embedding of $C_4\times C_2$ in the
rational point group. Its image is a subgroup of eight points.

Source: Andrew Sutherland, [MIT 18.783, Lecture 25](https://math.mit.edu/classes/18.783/2025/LectureNotes25.pdf), Fall 2025, proof of Theorem 25.6, p. 8, gives the model of $X_0(15)$ and its torsion order eight. The coordinates, group law certificate and invariant factors are derived here. -/
public theorem xzero_fifteen_explicit_order_eight_subgroup :
    let E : Affine ℚ := ⟨1,1,1,-10,-10⟩
    ∃ (hP : E.Nonsingular (-2) 3) (hT : E.Nonsingular (-1) 0) (hQ : E.Nonsingular 3 (-2))
      (f : ZMod 4 × ZMod 2 →+ E.Point),
      Function.Injective f ∧ f (1,0) = Point.some _ _ hP ∧ f (0,1) = Point.some _ _ hT ∧
      2 • Point.some _ _ hP = Point.some _ _ hQ ∧ Nat.card f.range = 8 := by
  classical
  intro E
  have hP : W.Nonsingular (-2) 3 := by norm_num [nonsingular_iff',equation_iff,W]
  have hQ : W.Nonsingular 3 (-2) := by norm_num [nonsingular_iff',equation_iff,W]
  have hT : W.Nonsingular (-1) 0 := by norm_num [nonsingular_iff',equation_iff,W]
  let P := Point.some _ _ hP; let Q := Point.some _ _ hQ; let T := Point.some _ _ hT
  have dbl : 2 • P=Q := by
    rw [two_nsmul,show P+P=_ from Point.add_self_of_Y_ne (h₁ := hP) (by norm_num [W,negY])]
    change Point.some _ _ _ = Point.some _ _ _; rw [Point.some.injEq]
    norm_num [slope,addX,addY,negAddY,negY,W]
  have T2 : 2 • T=0 := by rw [two_nsmul]; exact Point.add_self_of_Y_eq (by norm_num [W,negY])
  have Q2 : 2 • Q=0 := by rw [two_nsmul]; exact Point.add_self_of_Y_eq (by norm_num [W,negY])
  have P4 : 4 • P=0 := by calc 4 • P = 2 • (2 • P) := by abel
                               _ = 0 := by rw [dbl,Q2]
  have op : addOrderOf P=4 := by
    have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr P4
    have no : ¬ addOrderOf P ∣ 2 := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero,dbl]; exact Point.some_ne_zero _
    obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp dv
    interval_cases i <;> simp_all
  let f := (cyc 4 P P4).coprod (cyc 2 T T2)
  have val (a : ZMod 4) (b : ZMod 2) : f (a,b)=a.val • P+b.val • T := by simp [f,cyc_val]
  have inj : Function.Injective f := (AddMonoidHom.ker_eq_bot_iff _).mp (by
    rw [AddSubgroup.eq_bot_iff_forall]; rintro ⟨a,b⟩ h
    change f (a,b)=0 at h; rw [val] at h
    have m := congrArg (fun x : W.Point => (2:ℕ) • x) h
    change 2 • (a.val • P+b.val • T)=2 • (0:W.Point) at m
    have twiceT : 2 • (b.val • T)=0 := by rw [smul_comm,T2,nsmul_zero]
    simp only [nsmul_add,twiceT,add_zero,nsmul_zero,smul_smul] at m
    have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr m; rw [op] at dv
    have lt := a.val_lt; have alt : a.val=0 ∨ a.val=2 := by omega
    have blt := b.val_lt; have balt : b.val=0 ∨ b.val=1 := by omega
    rcases alt with a0|a2 <;> rcases balt with b0|b1
    · apply Prod.ext <;> apply ZMod.val_injective <;> assumption
    · rw [a0,b1,zero_nsmul,one_smul,zero_add] at h; exact False.elim (Point.some_ne_zero _ h)
    · rw [a2,b0,zero_nsmul,add_zero,dbl] at h; exact False.elim (Point.some_ne_zero _ h)
    · rw [a2,b1,one_smul,dbl] at h
      have eqn : Q=T := by calc Q = -T := eq_neg_of_add_eq_zero_left h
                                _ = T := by
                                  change -Point.some _ _ _=_; rw [Point.neg_some]
                                  congr 1; norm_num [negY,W]
      have := (Point.some.inj eqn).1; norm_num at this)
  refine ⟨hP,hT,hQ,f,inj,by simp [val,P,show (1:ZMod 4).val=1 by decide],
    by simp [val,T,show (1:ZMod 2).val=1 by decide],dbl,?_⟩
  change Nat.card (Set.range f)=8
  rw [←Nat.card_congr (Equiv.ofInjective f inj)]; simp

end WeierstrassCurve.Affine
