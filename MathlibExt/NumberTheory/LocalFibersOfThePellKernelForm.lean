/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace MetaMathlibExt
namespace PellLocalForm
noncomputable section
/-- The norm form attached to the point (2,1,1). -/
public def F {R : Type*} [CommRing R] (x y : R) := 2*x^2+3*x*y+4*y^2
public abbrev Sol (R : Type*) [CommRing R] := {z : R×R // F z.1 z.2=1}
public def count (n : ℕ) := Nat.card (Sol (ZMod n))
private lemma mapF {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : R) :
    f (F x y)=F (f x) (f y) := by simp [F,map_ofNat]
private def transSol {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) : Sol R ≃ Sol S where
  toFun z := ⟨(e z.1.1,e z.1.2),(mapF e.toRingHom _ _).symm.trans ((congrArg e z.2).trans
    (map_one e))⟩
  invFun z := ⟨(e.symm z.1.1,e.symm z.1.2),(mapF e.symm.toRingHom _ _).symm.trans
    ((congrArg e.symm z.2).trans (map_one e.symm))⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
private def prodSol (R S : Type*) [CommRing R] [CommRing S] : Sol (R×S) ≃ Sol R×Sol S where
  toFun z := (⟨(z.1.1.1,z.1.2.1),congrArg Prod.fst z.2⟩,⟨(z.1.1.2,z.1.2.2),congrArg Prod.snd z.2⟩)
  invFun z := ⟨((z.1.1.1,z.2.1.1),(z.1.1.2,z.2.1.2)),Prod.ext z.1.2 z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
private lemma copCount {a b : ℕ} (h : a.Coprime b) : count (a*b)=count a*count b := by
  rw [count,count,count,←Nat.card_prod]
  exact Nat.card_congr ((transSol (ZMod.chineseRemainder h)).trans (prodSol ..))
private lemma nolift (x y : ℤ) : F x y≠1 := by
  intro h; have eq : (4*x+3*y)^2+23*y^2=8 := by dsimp [F] at h; linear_combination 8*h
  have zero : y=0 := by
    by_contra ne; have bd : 1≤|y| := by have := abs_pos.mpr ne; omega
    nlinarith [sq_nonneg (4*x+3*y),sq_abs y,mul_self_le_mul_self (by decide : (0:ℤ)≤1) bd]
  rw [zero] at h; simp only [F,mul_zero,zero_pow (by decide : 2≠0),add_zero] at h; omega
private lemma divide {R : Type*} [CommRing R] (d t v : R) (h : IsUnit d) (e : F t v = d ^ 2) :
    Nonempty (Sol R) := by
  obtain ⟨u,hu⟩ := h.exists_right_inv; refine ⟨⟨(t*u,v*u),?_⟩⟩
  calc
    F (t*u) (v*u) = F t v*u^2 := by unfold F; ring
    _ = 1 := by rw [e,←mul_pow,hu,one_pow]
private lemma everywhere (m : ℕ) (hm : 0 < m) : Nonempty (Sol (ZMod m)) := by
  obtain ⟨k,n,hn,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'; have h := Nat.coprime_two_left.mpr hn
  let e := (transSol (ZMod.chineseRemainder (h.pow_left k))).trans (prodSol ..)
  have s : IsUnit (13:ZMod (2^k)) := (ZMod.isUnit_iff_coprime 13 _).mpr
    ((by decide : Nat.Coprime 13 2).pow_right k)
  obtain ⟨a⟩ := divide _ (-9) 7 s (by unfold F; norm_num)
  have t : IsUnit (2:ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr h
  obtain ⟨b⟩ := divide _ 0 1 t (by unfold F; ring)
  exact ⟨e.symm (a,b)⟩
private def pack (m p : ℕ) [NeZero m] [NeZero p] : ZMod m×ZMod p ≃ ZMod (m*p) where
  toFun s := ↑(s.1.val+m*s.2.val)
  invFun z := (↑z.val,↑(z.val/m))
  left_inv := by
    rintro ⟨x,y⟩; have h : x.val+m*y.val<m*p := by
      nlinarith [x.val_lt,y.val_lt,Nat.mul_le_mul_left m (Nat.succ_le_of_lt y.val_lt)]
    simp only [ZMod.val_natCast_of_lt h]; apply Prod.ext
    · simp
    · rw [Nat.add_mul_div_left _ _ (NeZero.pos m),Nat.div_eq_of_lt x.val_lt,zero_add,
      ZMod.natCast_zmod_val]
  right_inv z := by
    have h : z.val/m<p := (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (by simpa [mul_comm]
      using z.val_lt)
    change (↑((z.val:ZMod m).val+m*((z.val/m:ℕ):ZMod p).val):ZMod (m*p))=z
    rw [ZMod.val_natCast,ZMod.val_natCast_of_lt h,Nat.mod_add_div,ZMod.natCast_zmod_val]
private abbrev P (n : ℕ) := ZMod n × ZMod n
private def joinP (m p : ℕ) [NeZero m] [NeZero p] : P m × P p ≃ P (m*p) where
  toFun t := (pack m p (t.1.1,t.2.1),pack m p (t.1.2,t.2.2))
  invFun z := (((pack m p).symm z.1|>.1,((pack m p).symm z.2).1),(((pack m p).symm z.1).2,
    ((pack m p).symm z.2).2))
  left_inv := by rintro ⟨⟨x,y⟩,u,v⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp
private def dx {R : Type*} [CommRing R] (x y : R) := 4*x+3*y
private def dy {R : Type*} [CommRing R] (x y : R) := 3*x+8*y
private def quotientErr (m : ℕ) [NeZero m] (z : P m) : ℤ := (F (z.1.val:ℤ) z.2.val-1)/m
private def linear (p m : ℕ) [NeZero m] (z : P m) (d : P p) :=
  (quotientErr m z:ZMod p)+dx (z.1.val:ZMod p) z.2.val*d.1+dy (z.1.val:ZMod p) z.2.val*d.2=0
private lemma eqOne {m : ℕ} (x y : ℤ) : F (x:ZMod m) (y:ZMod m)=1 ↔ (m:ℤ) ∣ F x y-1 := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [F,sub_eq_zero]
private lemma liftTest {m p : ℕ} [NeZero m] [NeZero p] (hm : p ∣ m) (z : P m) (d : P p) :
    F (joinP m p (z,d)).1 (joinP m p (z,d)).2=1 ↔ F z.1 z.2=1 ∧ linear p m z d := by
  let X : ℤ := z.1.val; let Y : ℤ := z.2.val; let I : ℤ := d.1.val; let J : ℤ := d.2.val
  let l := dx X Y*I+dy X Y*J
  have exp : F (X+(m:ℤ)*I) (Y+m*J)-1=F X Y-1+m*l+(m:ℤ)^2*F I J := by unfold l dx dy F; ring
  have orig : F z.1 z.2=1 ↔ (m:ℤ)∣F X Y-1 := by simpa [X,Y] using (eqOne (m:=m) X Y)
  change F (↑(z.1.val+m*d.1.val):ZMod (m*p)) ↑(z.2.val+m*d.2.val)=1 ↔ _
  have big := eqOne (m:=m*p) (X+m*I) (Y+m*J); rw [exp] at big; push_cast [X,Y,I,J] at big
  push_cast; rw [big,orig]; change (m:ℤ)*p ∣ F X Y-1+m*l+(m:ℤ)^2*F I J ↔ _
  have lin : linear p m z d ↔ (p:ℤ)∣quotientErr m z+l := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [linear,l,X,Y,I,J,dx,dy,add_assoc]
  rw [lin]; have a : (p:ℤ)∣m := by exact_mod_cast hm
  have m0 : (m:ℤ)≠0 := by exact_mod_cast NeZero.ne m
  have huge : (m:ℤ)*p ∣ (m:ℤ)^2*F I J := by obtain ⟨t,ht⟩ := a; exact ⟨t*F I J,by rw [ht]; ring⟩
  rw [dvd_add_left huge]; constructor
  · rintro ⟨t,ht⟩; have u : F X Y-1=(m:ℤ)*(p*t-l) := by linarith only [ht]
    refine ⟨⟨_,u⟩,t,?_⟩; change (F X Y-1)/m+l=_; rw [u,Int.mul_ediv_cancel_left _ m0]; ring
  · rintro ⟨⟨t,ht⟩,u,hu⟩; change (F X Y-1)/m+l=(p:ℤ)*u at hu
    rw [ht,Int.mul_ediv_cancel_left _ m0] at hu; exact ⟨u,by rw [ht]; linear_combination (m:ℤ)*hu⟩
private def digitEquiv {p : ℕ} [Fact p.Prime] (A B E : ZMod p) (h : A ≠ 0 ∨ B ≠ 0) :
    {v : P p // E+A*v.1+B*v.2=0} ≃ ZMod p := by
  classical
  by_cases a : A=0
  · have b := h.resolve_left (not_not.mpr a)
    exact { toFun := fun v => v.1.1
            invFun := fun x => ⟨(x,-E/B),by rw [a]; field_simp; ring⟩
            left_inv := by
              rintro ⟨⟨x,y⟩,h⟩; apply Subtype.ext; change (x,-E/B)=(x,y); congr 1
              apply (div_eq_iff b).mpr; dsimp at h; rw [a] at h; linear_combination -h
            right_inv := fun _ => rfl }
  · exact { toFun := fun v => v.1.2
            invFun := fun y => ⟨(-(E+B*y)/A,y),by field_simp; ring⟩
            left_inv := by
              rintro ⟨⟨x,y⟩,h⟩; apply Subtype.ext; change (-(E+B*y)/A,y)=(x,y); congr 1
              apply (div_eq_iff a).mpr; dsimp at h; linear_combination -h
            right_inv := fun _ => rfl }
private lemma countStep {m p : ℕ} [NeZero m] [Fact p.Prime] (hm : p ∣ m)
    (smooth : ∀ x y : ZMod p,F x y=1 → dx x y≠0 ∨ dy x y≠0) : count (m*p)=count m*p := by
  classical
  let e := Equiv.subtypeEquiv (joinP m p) (p:=fun zd => F zd.1.1 zd.1.2=1 ∧
    linear p m zd.1 zd.2) (q:=fun z => F z.1 z.2=1) (fun t => (liftTest hm t.1 t.2).symm)
  let red := ZMod.castHom hm (ZMod p)
  have nz (u : Sol (ZMod m)) : dx (u.1.1.val:ZMod p) u.1.2.val≠0 ∨ dy (u.1.1.val:ZMod p)
    u.1.2.val≠0 := by
    apply smooth; have h := congrArg red u.2; rw [mapF,map_one] at h
    have c (x : ZMod m) : red x=(x.val:ZMod p) := by
      nth_rw 1 [←ZMod.natCast_zmod_val x]; exact map_natCast ..
    rwa [c,c] at h
  let mid : {t : P m×P p // F t.1.1 t.1.2=1 ∧ linear p m t.1 t.2} ≃ (u : Sol (ZMod m)) × {d :
    P p // linear p m u.1 d} :=
    { toFun := fun t => ⟨⟨t.1.1,t.2.1⟩,t.1.2,t.2.2⟩
      invFun := fun t => ⟨(t.1.1,t.2.1),t.1.2,t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let D (u : Sol (ZMod m)) : {d : P p // linear p m u.1 d} ≃ ZMod p := digitEquiv _ _ _ (nz u)
  have h := Nat.card_congr (e.symm.trans mid); change count (m*p)=_ at h
  rw [h,Nat.card_sigma]
  simp only [fun u => Nat.card_congr (D u),ZMod.card,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,count,Nat.card_eq_fintype_card]
private lemma powers (p b : ℕ) [Fact p.Prime]
    (sm : ∀ x y : ZMod p,F x y=1 → dx x y≠0 ∨ dy x y≠0) (n : ℕ) (h : count p=b) : count
      (p^(n+1))=b*p^n := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [pow_succ p (n+1),countStep (dvd_pow_self p (by omega)) sm,ih,pow_succ]; ring
private lemma baseCount (p : ℕ) [NeZero p] : count p=(Finset.univ.filter (fun z : P p => F
    z.1 z.2=1)).card := by
  rw [count,Nat.card_eq_fintype_card]; exact Fintype.card_subtype _
end
end PellLocalForm
open PellLocalForm

/-- **Local representation counts for the Pell kernel form of discriminant minus twenty-three.**
The point (2,1,1) on B²+BC+6C²=A³ yields F(T,U)=2T²+3TU+4U². No integral pair represents
one: 8F=(4T+3U)²+23U² forces U=0, then 2T²=1 is impossible. Nevertheless every positive
modulus admits a solution. Use (0,1/2) on the odd part and (−9/13,7/13) on the power of two,
then combine by the Chinese remainder theorem. A solution is primitive modulo the modulus.

For a,b,c≥1 the number of ordered solutions modulo m=2ᵃ3ᵇ23ᶜ is
2ᵃ⁻¹·(2·3ᵇ⁻¹)·(2·23ᶜ). There are respectively 1,2,46 solutions modulo 2,3,23. Each has a
nonzero partial derivative modulo its prime p. Writing a lift as (T+pⁿi,U+pⁿj) therefore
gives one affine linear equation in i,j over the residue field and exactly p possibilities.
In particular there are 304704 solutions modulo 457056.

Source: S. Hambleton and F. Lemmermeyer, *Arithmetic of Pell surfaces*,
[Proposition 6.2 and example, p. 11](https://arxiv.org/pdf/1108.6305#page=11). The local counts are derived here. -/
public theorem
    local_representation_counts_for_the_pell_kernel_form_of_discriminant_minus_twenty_three :
    (∀ x y : ℤ,F x y≠1) ∧ (∀ m : ℕ,0<m → Nonempty (Sol (ZMod m))) ∧
    (∀ a b c : ℕ,count (2^(a+1)*3^(b+1)*23^(c+1))=2^a*(2*3^b)*(2*23^(c+1))) ∧
      count 457056=304704 := by
  have countAll (a b c : ℕ) : count (2^(a+1)*3^(b+1)*23^(c+1))=2^a*(2*3^b)*(2*23^(c+1)) := by
    let p3 : Fact (Nat.Prime 3) := ⟨by decide⟩; let p23 : Fact (Nat.Prime 23) := ⟨by decide⟩
    have v (p q i j : ℕ) (h : p.Coprime q) : (p^i).Coprime (q^j) := (h.pow_left i).pow_right j
    rw [copCount (Nat.Coprime.mul_left (v 2 23 _ _ (by decide)) (v 3 23 _ _ (by decide))),
      copCount (v 2 3 _ _ (by decide))]
    rw [powers 2 1 (by decide +kernel) a (by rw [baseCount]; decide +kernel),powers 3 2
      (by decide +kernel) b (by rw [baseCount]; decide +kernel),powers 23 46
        (by decide +kernel) c (by rw [baseCount]; decide +kernel),pow_succ]; ring
  exact ⟨nolift,everywhere,countAll,by simpa using countAll 4 2 1⟩
end MetaMathlibExt
