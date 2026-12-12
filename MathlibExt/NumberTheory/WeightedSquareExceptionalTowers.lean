/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeometryOfNumbers.WeightedFourthSquare
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquare
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquareConverse
import Mathlib.Tactic

namespace MetaMathlibExt
private abbrev four (d n : ℕ) := ∃ x y z w : ℕ, x^2+y^2+z^2+d*w^2=n
private lemma ordinary {d n : ℕ} (h : ¬ ∃ a b : ℕ, n=4^a*(8*b+7)) : four d n := by
  obtain ⟨x,y,z,h⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven n h
  exact ⟨x,y,z,0,by simpa using h⟩
private lemma addOne (d n : ℕ) (le : d ≤ n) (h4 : (n - d) % 4 ≠ 0)
    (h8 : (n - d) % 8 ≠ 7) : four d n := by
  have h : ¬∃ a b : ℕ,n-d=4^a*(8*b+7) := by
    rintro ⟨a,b,e⟩; cases a with
    | zero => rw [e] at h8; simp at h8
    | succ a => rw [e,pow_succ',mul_assoc] at h4; simp at h4
  obtain ⟨x,y,z,e⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven _ h
  exact ⟨x,y,z,1,by rw [e]; simp; omega⟩
private lemma lower (d a b : ℕ) (h : four d (4 ^ a * (8 * b + 7))) : d≤4^a*(8*b+7) := by
  obtain ⟨x,y,z,w,e⟩ := h; by_cases zero : w=0
  · subst w; simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero] at e
    exact False.elim (Nat.not_exists_four_pow_mul_eight_mul_add_seven_of_exists_three_squares _
      ⟨x,y,z,e⟩ ⟨a,b,rfl⟩)
  · have v := Nat.mul_le_mul_left d (Nat.one_le_pow 2 w (by omega)); nlinarith
private lemma scale (d n : ℕ) : four d n → four d (4*n) := by
  rintro ⟨x,y,z,w,rfl⟩; exact ⟨2*x,2*y,2*z,2*w,by ring⟩
private lemma descend (d n : ℕ) (hd : d % 8 = 1) (hn : n % 2 = 0) : four d (4*n) ↔ four d n := by
  refine ⟨?_,scale d n⟩; rintro ⟨x,y,z,w,e⟩
  have mod8 := congrArg (fun m : ℕ ↦ (m:ZMod 8)) e
  have v : (d:ZMod 8)=1 := by rw [← ZMod.natCast_mod d 8,hd]; rfl
  have zero : ((4*n:ℕ):ZMod 8)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (by omega)
  rw [zero] at mod8; push_cast at mod8; rw [v,one_mul] at mod8
  have chk := (by decide +kernel : ∀ i j k l : ZMod 8, i^2+j^2+k^2+l^2=0 →
    i.val%2=0 ∧ j.val%2=0 ∧ k.val%2=0 ∧ l.val%2=0) _ _ _ _ mod8
  simp only [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 2∣8)] at chk
  obtain ⟨a,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr chk.1
  obtain ⟨b,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr chk.2.1
  obtain ⟨c,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr chk.2.2.1
  obtain ⟨t,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr chk.2.2.2
  exact ⟨a,b,c,t,by nlinarith only [e]⟩
private lemma oneLayer (d a b : ℕ) (hd : d % 8 = 1) :
    four d (4^a*(8*b+7)) ↔ d≤(if a=0 then 1 else 4)*(8*b+7) := by
  cases a with
  | zero => simp only [pow_zero,ite_true,one_mul]; refine ⟨by simpa using lower d 0 b,?_⟩
            intro h; exact addOne _ _ h (by omega) (by omega)
  | succ a =>
    simp only [Nat.succ_ne_zero,ite_false]; induction a with
    | zero => rw [pow_one]; refine ⟨by simpa only [pow_one] using lower d 1 b,?_⟩
              intro h; exact addOne _ _ h (by omega) (by omega)
    | succ a ih =>
      rw [pow_succ' 4 (a+1),mul_assoc,descend _ _ hd,ih]
      rw [pow_succ' 4 a,mul_assoc]; omega
private lemma divideWeight (d n : ℕ) : four (4*d) (4*n) ↔ four d n := by
  constructor
  · rintro ⟨x,y,z,w,e⟩
    have H := congrArg (fun m : ℕ ↦ (m:ZMod 4)) e; push_cast at H
    rw [show (4:ZMod 4)=0 by decide] at H; simp only [zero_mul,add_zero] at H
    have c := (by decide : ∀ a b c : ZMod 4,
      a^2+b^2+c^2=0 → a.val%2=0 ∧ b.val%2=0 ∧ c.val%2=0) _ _ _ H
    simp only [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 2∣4)] at c
    obtain ⟨i,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr c.1
    obtain ⟨j,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr c.2.1
    obtain ⟨k,rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr c.2.2
    exact ⟨i,j,k,w,by nlinarith only [e]⟩
  · rintro ⟨x,y,z,w,rfl⟩; exact ⟨2*x,2*y,2*z,w,by ring⟩
private lemma eightLayer (b a j : ℕ) : four (8*4^b) (4^a*(8*j+7)) ↔ b<a := by
  induction b generalizing a with
  | zero =>
    rw [pow_zero,mul_one]
    rw [show four 8 (4^a*(8*j+7)) ↔ _ from Nat.represented_fourth_weight_eight_iff _]
    cases a with
    | zero => simp
    | succ a => rw [pow_succ',mul_assoc]; omega
  | succ b ih => cases a with
    | zero => simp only [pow_zero,one_mul,Nat.not_lt_zero,iff_false]; rintro ⟨x,y,z,w,e⟩
              have h : (x^2+y^2+z^2)%8=7 := by
                rw [show 8*4^(b+1)*w^2=8*(4^(b+1)*w^2) by ring] at e; omega
              exact Nat.not_exists_four_pow_mul_eight_mul_add_seven_of_exists_three_squares _
                ⟨x,y,z,rfl⟩ ⟨0,(x^2+y^2+z^2)/8,by simp; omega⟩
    | succ a => rw [show 8*4^(b+1)=4*(8*4^b) by ring,pow_succ' 4 a,mul_assoc,divideWeight,ih]; omega

/-- **The omitted integers for two families of weighted four-square forms.**
Consider $x^2+y^2+z^2+dw^2$ with $x,y,z,w\ge0$. If $d\equiv1\pmod8$, the positive integers it omits
are the $n\equiv7\pmod8$ with $n<d$, and the $4^a(8j+7)$ with $a\ge1$ and $4(8j+7)<d$. If
$d=8\cdot4^b$, it omits exactly the $4^a(8j+7)$ with $a\le b$.

Source: P. L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 18, Example 2,
p. 222; posed as an exercise after Proposition 19.9, Chapter 19 §2.2, p. 242,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=242>.
The exact missing sets are derived using the three-square theorem. -/
public theorem exceptional_towers_for_three_squares_and_a_weight :
    (∀ d n : ℕ, d%8=1 → ((¬∃ x y z w : ℕ,x^2+y^2+z^2+d*w^2=n) ↔
      (∃ j, n=8*j+7 ∧ n<d) ∨ ∃ a j, 0<a ∧ n=4^a*(8*j+7) ∧ 4*(8*j+7)<d)) ∧
    (∀ b n : ℕ,(¬∃ x y z w : ℕ,x^2+y^2+z^2+(8*4^b)*w^2=n) ↔
      ∃ a j, a≤b ∧ n=4^a*(8*j+7)) := by
  constructor
  · intro d n hd; constructor
    · intro h; by_cases E : ∃ a b : ℕ,n=4^a*(8*b+7)
      · obtain ⟨a,b,rfl⟩ := E; have q := (oneLayer d a b hd).not.mp h
        cases a with
        | zero =>
          simp only [ite_true,one_mul,not_le] at q; exact Or.inl ⟨b,by simp,by simpa using q⟩
        | succ a => simp only [Nat.succ_ne_zero,ite_false,not_le] at q
                    exact Or.inr ⟨_,b,by omega,rfl,q⟩
      · exact False.elim (h (ordinary E))
    · rintro (⟨j,rfl,h⟩|⟨a,j,ha,rfl,h⟩)
      · simpa using (oneLayer d 0 j hd).not.mpr (by simp [h])
      · exact (oneLayer d a j hd).not.mpr (by rw [ite_eq_right ha.ne']; omega)
  · intro b n; constructor
    · intro h; by_cases E : ∃ a j : ℕ,n=4^a*(8*j+7)
      · obtain ⟨a,j,rfl⟩ := E; exact ⟨a,j,le_of_not_gt (fun e ↦ h ((eightLayer b a j).mpr e)),rfl⟩
      · exact False.elim (h (ordinary E))
    · rintro ⟨a,j,h,rfl⟩; exact (eightLayer b a j).not.mpr (by omega)

end MetaMathlibExt
