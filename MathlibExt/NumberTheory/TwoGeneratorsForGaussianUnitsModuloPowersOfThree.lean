/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Gaussian units at powers of the inert prime three -/

namespace MetaMathlibExt
open Ideal
private abbrev G := GaussianInt
private abbrev A : G := ⟨1,1⟩
private abbrev B : G := ⟨1,3⟩
private abbrev m (n : ℕ) : G := 3^(n+1)
private abbrev I (n : ℕ) := span {m n}
private abbrev f (n : ℕ) := Ideal.Quotient.mk (I n)
private lemma eqf {a b : G} {n : ℕ} : f n a=f n b ↔ m n∣a-b :=
  Ideal.Quotient.eq.trans mem_span_singleton
private lemma coords (k : ℤ) (z : G) : (k:G)∣z ↔ k∣z.re ∧ k∣z.im := by
  constructor
  · rintro ⟨w,rfl⟩; exact ⟨⟨w.re,by simp [Zsqrtd.re_mul]⟩,⟨w.im,by simp [Zsqrtd.im_mul]⟩⟩
  · rintro ⟨⟨u,U⟩,⟨v,V⟩⟩; exact ⟨⟨u,v⟩,Zsqrtd.ext (by simpa [Zsqrtd.re_mul] using U)
      (by simpa [Zsqrtd.im_mul] using V)⟩
private def rnd (z : G) : G := ⟨z.re%3,z.im%3⟩
private lemma round (z : G) : f 0 (rnd z)=f 0 z := by
  apply eqf.mpr; change ((3:ℤ):G)∣_; rw [coords]; change 3∣z.re%3-z.re ∧ 3∣z.im%3-z.im; omega
private lemma modThree (z : G) : ∃ u v : Fin 3, f 0 z=f 0 (⟨u.val,v.val⟩:G) := by
  have C (x : ℤ) : ∃ i : Fin 3, (i.val:ℤ)=x%3 := by
    refine ⟨⟨(x%3).toNat,by omega⟩,by change ((x%3).toNat:ℤ)=_; omega⟩
  obtain ⟨u,U⟩ := C z.re; obtain ⟨v,V⟩ := C z.im; exact ⟨u,v,by rw [U,V]; exact (round z).symm⟩
private lemma firstPower (z : G) (Z : f 0 z ≠ 0) : ∃ k : Fin 8, f 0 z=f 0 (A^k.val) := by
  obtain ⟨u,v,H⟩ := modThree z
  have M : (u.val,v.val)≠(0,0) := by
    intro h; apply Z; rw [H]; obtain ⟨a,b⟩ := Prod.ext_iff.mp h
    change u.val=0 at a; change v.val=0 at b; rw [a,b]; exact map_zero _
  have table : ∀ u v : Fin 3, (u.val,v.val)≠(0,0) → ∃ k : Fin 8,
      ((u.val:ℤ)-(A^k.val).re)%3=0 ∧ ((v.val:ℤ)-(A^k.val).im)%3=0 := by decide +kernel
  obtain ⟨k,K,L⟩ := table u v M; refine ⟨k,H.trans (eqf.mpr ?_)⟩
  change ((3:ℤ):G)∣_; rw [coords]; exact ⟨Int.dvd_of_emod_eq_zero K,Int.dvd_of_emod_eq_zero L⟩
private lemma baseInj {a b : Fin 8} (H : f 0 (A ^ a.val) = f 0 (A ^ b.val)) : a=b := by
  have t := eqf.mp H; change ((3:ℤ):G)∣_ at t; rw [coords] at t
  exact (show ∀ a b : Fin 8, 3∣(A^a.val).re-(A^b.val).re → 3∣(A^a.val).im-(A^b.val).im → a=b by
    decide +kernel) a b t.1 t.2
private lemma leading (U c : G) (H : U = 1 + 3 * c) (n : ℕ) :
    ∃ d : G, U^(3^n)=1+m n*d ∧ f 0 d=f 0 c := by
  induction n with
  | zero => exact ⟨c,by simpa [m] using H,rfl⟩
  | succ n ih =>
    obtain ⟨d,D,L⟩ := ih
    let t := (3:G)^n; let b := d+3*(t*d^2+t^2*d^3)
    refine ⟨b,?_,?_⟩
    · rw [pow_succ (3:ℕ) n,pow_mul,D]; dsimp only [b,t,m]; simp only [pow_succ (3:G)]; ring
    · rw [← L]; apply eqf.mpr; exact ⟨_,show b-d=3*(t*d^2+t^2*d^3) by dsimp [b]; ring⟩
private lemma linear (z : G) (n a : ℕ) :
    f (n+1) ((1+m n*z)^a)=f (n+1) (1+m n*(a:G)*z) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,map_mul,ih,← map_mul]; apply eqf.mpr
    refine ⟨(3:G)^n*(a:G)*z^2,?_⟩; dsimp only [m]; push_cast; simp only [pow_succ (3:G)]; ring
private lemma drop {a b : G} {n : ℕ} (H : f (n + 1) a = f (n + 1) b) : f n a=f n b :=
  eqf.mpr ((pow_dvd_pow (3:G) (show n+1≤n+1+1 by omega)).trans (eqf.mp H))
private lemma cancelDigit (n : ℕ) (a b : G) : f (n+1) (m n*a)=f (n+1) (m n*b) ↔ f 0 a=f 0 b := by
  rw [eqf,eqf,← mul_sub]; dsimp only [m]; rw [pow_succ (3:G) (n+1)]; change m n*3∣m n*(a-b) ↔ 3∣a-b
  exact mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (3:G)≠0))
private abbrev prod (a b : ℕ) : G := A^a*B^b
private lemma digit (n a b c d : ℕ) :
    ∃ t : G, f (n+1) (prod (a+8*3^n*c) (b+3^n*d))=f (n+1) (prod a b+m n*t) ∧
      f 0 t=f 0 (prod a b *((c:G)*5+(d:G)*(⟨0,1⟩:G))) := by
  obtain ⟨u,U,H⟩ := leading (A^8) 5 (by decide) n
  obtain ⟨v,V,J⟩ := leading B (⟨0,1⟩:G) (by decide) n
  let C := (c:G)*u; let D := (d:G)*v; let t := prod a b*(C+D)
  refine ⟨t,?_,?_⟩
  · dsimp only [prod]; rw [pow_add,pow_add,pow_mul A (8*3^n) c,pow_mul A 8 (3^n),U,
      pow_mul B (3^n) d,V]; simp only [map_mul,linear]; simp only [← map_mul]; apply eqf.mpr
    refine ⟨(3:G)^n*prod a b*C*D,?_⟩; dsimp [C,D,t,prod,m]; simp only [pow_succ (3:G)]; ring
  · dsimp [t,C,D]; simp only [map_mul,map_add,H,J,map_ofNat,map_natCast]
private lemma un (a b : ℕ) : IsUnit (f 0 (prod a b)) := by
  have U : IsUnit (f 0 A) := IsUnit.of_mul_eq_one (f 0 (A^7)) (by
    rw [← map_mul,← map_one (f 0)]; apply eqf.mpr; exact ⟨⟨5,0⟩,by decide⟩)
  have Z : f 0 B=f 0 1 := eqf.mpr ⟨⟨0,1⟩,by decide⟩
  simp only [prod,map_mul,map_pow,Z,map_one,one_pow,mul_one]; exact U.pow a
private lemma digits (c : G) : ∃ u v : Fin 3, f 0 c=f 0 ((u.val:G)*5+(v.val:G)*(⟨0,1⟩:G)) := by
  obtain ⟨a,b,H⟩ := modThree c
  have cert : ∀ a b : Fin 3, ∃ u v : Fin 3, (3:ℤ)∣(a.val:ℤ)-u.val*5 ∧ (3:ℤ)∣(b.val:ℤ)-v.val := by
    decide
  obtain ⟨u,v,L,R⟩ := cert a b; refine ⟨u,v,H.trans (eqf.mpr ?_)⟩
  change ((3:ℤ):G)∣_; rw [coords]; simpa [Zsqrtd.re_mul,Zsqrtd.im_mul] using And.intro L R
private lemma digitsInj (c d e g : Fin 3)
    (H : f 0 ((c.val : G) * 5 + (d.val : G) * (⟨0, 1⟩ : G)) =
      f 0 ((e.val : G) * 5 + (g.val : G) * (⟨0, 1⟩ : G))) : c=e ∧ d=g := by
  have T := eqf.mp H; change ((3:ℤ):G)∣_ at T; rw [coords] at T
  have L : (3:ℤ)∣(c.val:ℤ)*5-e.val*5 ∧ (3:ℤ)∣(d.val:ℤ)-g.val := by
    simpa [Zsqrtd.re_mul,Zsqrtd.im_mul] using T
  exact (show ∀ c d e g : Fin 3, (3:ℤ)∣(c.val:ℤ)*5-e.val*5 → (3:ℤ)∣(d.val:ℤ)-g.val → c=e ∧ d=g by
    decide) _ _ _ _ L.1 L.2
private abbrev exps (n : ℕ) := Fin (8*3^n) × Fin (3^n)
private abbrev word {n : ℕ} (t : exps n) := prod t.1.val t.2.val
private abbrev code (n : ℕ) (t : exps n) := f n (word t)
private def blocks (N : ℕ) (P : 0 < N) : Fin N × Fin 3 ≃ Fin (N*3) where
  toFun x := ⟨x.1.val+N*x.2.val,by
    have U := x.1.isLt; have V := x.2.isLt
    nlinarith [Nat.mul_le_mul_left N (by omega : x.2.val+1≤3)]⟩
  invFun i := (⟨i.val%N,Nat.mod_lt _ P⟩,⟨i.val/N,(Nat.div_lt_iff_lt_mul P).mpr (by
    simpa only [Nat.mul_comm 3 N] using i.isLt)⟩)
  left_inv x := by
    apply Prod.ext <;> apply Fin.ext <;>
      simp [Nat.add_mul_div_left,P,Nat.div_eq_of_lt x.1.isLt,Nat.mod_eq_of_lt x.1.isLt]
  right_inv x := Fin.ext (Nat.mod_add_div ..)
private noncomputable def up (n : ℕ) : (exps n × (Fin 3 × Fin 3)) ≃ exps (n+1) :=
  ((Equiv.prodProdProdComm _ _ _ _).trans ((blocks (8*3^n) (by positivity)).prodCongr
    (blocks (3^n) (by positivity)))).trans
    ((finCongr (by simp [pow_succ,mul_assoc])).prodCongr (finCongr (pow_succ _ _).symm))
private lemma liftCode (n : ℕ) (x : exps n) (c : Fin 3 × Fin 3) :
    ∃ t : G, f (n+1) (word (up n (x,c)))=f (n+1) (word x+m n*t) ∧
      f 0 t=f 0 (word x)*f 0 ((c.1.val:G)*5+(c.2.val:G)*(⟨0,1⟩:G)) := by
  obtain ⟨t,H,E⟩ := digit n x.1.val x.2.val c.1.val c.2.val; exact ⟨t,H,E.trans (map_mul ..)⟩
private lemma down (n : ℕ) (a b : G) : f n (a+m n*b)=f n a := eqf.mpr ⟨b,by ring⟩
private lemma reduced (n : ℕ) (x : exps n) (c : Fin 3 × Fin 3) :
    f n (word (up n (x,c)))=f n (word x) := by
  obtain ⟨t,H,_⟩ := liftCode n x c; exact (drop H).trans (down ..)
private lemma inject (n : ℕ) : Function.Injective (code n) := by
  induction n with
  | zero =>
    rintro ⟨a,b⟩ ⟨c,d⟩ H
    have B0 : b=0 := Fin.ext (by have := b.isLt; change b.val<1 at this; omega)
    have D : d=0 := Fin.ext (by have := d.isLt; change d.val<1 at this; omega)
    subst b; subst d; change f 0 (A^a.val*B^0)=f 0 (A^c.val*B^0) at H
    simp only [pow_zero B,mul_one] at H; exact Prod.ext (baseInj H) rfl
  | succ n ih =>
    intro x y H; obtain ⟨⟨a,c⟩,rfl⟩ := (up n).surjective x
    obtain ⟨⟨b,d⟩,rfl⟩ := (up n).surjective y
    have L := drop H; rw [reduced,reduced] at L; obtain rfl := ih L
    obtain ⟨t,T,V⟩ := liftCode n a c; obtain ⟨s,S,W⟩ := liftCode n a d
    have E := T.symm.trans (H.trans S); simp only [map_add,add_right_inj] at E
    have F := V.symm.trans (((cancelDigit n t s).mp E).trans W)
    obtain ⟨C,D⟩ := digitsInj _ _ _ _ ((un a.1.val a.2.val).mul_left_cancel F)
    rw [show c=d from Prod.ext C D]
private lemma generate (n : ℕ) (z : G) (Z : f 0 z ≠ 0) : ∃ a : exps n, code n a=f n z := by
  induction n with
  | zero => obtain ⟨a,H⟩ := firstPower z Z; refine ⟨(a,0),?_⟩; simpa [code,word,prod] using H.symm
  | succ n ih =>
    obtain ⟨a,E⟩ := ih; obtain ⟨d,D⟩ := eqf.mp E.symm
    let b := (un a.1.val a.2.val).unit
    obtain ⟨w,W⟩ := Ideal.Quotient.mk_surjective ((b⁻¹).val*f 0 d)
    obtain ⟨c,e,H⟩ := digits w; obtain ⟨t,T,L⟩ := liftCode n a (c,e)
    have U : f 0 t=f 0 d := by
      rw [L,← H,W,← show (b.val)=f 0 (word a) from (un a.1.val a.2.val).unit_spec,
        ← mul_assoc,Units.mul_inv,one_mul]
    refine ⟨up n (a,(c,e)),T.trans ?_⟩
    have add : z=word a+m n*d := by linear_combination D
    rw [add,map_add,map_add,(cancelDigit ..).mpr U]
private lemma units (n : ℕ) : IsUnit (f n A) ∧ IsUnit (f n B) ∧
    (f n A)^(8*3^n)=1 ∧ (f n B)^(3^n)=1 := by
  obtain ⟨a,A0,_⟩ := leading (A^8) 5 (by decide) n
  obtain ⟨b,B0,_⟩ := leading B (⟨0,1⟩:G) (by decide) n
  have h (z : G) : f n (1+m n*z)=1 := (down n 1 z).trans (map_one _)
  have pa : (f n A)^(8*3^n)=1 := by rw [← map_pow,pow_mul,A0,h]
  have pb : (f n B)^(3^n)=1 := by rw [← map_pow,B0,h]
  have base {z : G ⧸ I n} {a : ℕ} (Z : z^a=1) (pos : 0<a) : IsUnit z := by
    cases a with
    | zero => omega
    | succ a => exact IsUnit.of_mul_eq_one (z^a) ((pow_succ' z a).symm.trans Z)
  exact ⟨base pa (by positivity),base pb (by positivity),pa,pb⟩
private lemma classNonzero {n : ℕ} {z : G} (H : IsUnit (f n z)) : f 0 z≠0 := by
  have l : I n≤I 0  := by
    rw [span_singleton_le_span_singleton]; exact pow_dvd_pow _ (by omega : 0+1≤n+1)
  have proper : I 0≠⊤ := by
    intro t; have h : (1:G)∈I 0 := t ▸ Submodule.mem_top
    have D := mem_span_singleton.mp h; change ((3:ℤ):G)∣_ at D; rw [coords] at D
    exact (by decide : ¬(3:ℤ)∣1) D.1
  let _ : Nontrivial (G ⧸ I 0) := Ideal.Quotient.nontrivial_iff.mpr proper
  exact (H.map (Ideal.Quotient.factor l)).ne_zero

/-- **The classes of $1+i$ and $1+3i$ generate the units of $\mathbb Z[i]/(3^{k+1})$.**
For $k\in\mathbb N$, the classes $a$ of $1+i$ and $b$ of $1+3i$ are units of
$\mathbb Z[i]/(3^{k+1})$ with respective orders $8·3^k$ and $3^k$. Each unit is uniquely $a^r b^s$
with $0\le r<8·3^k$ and $0\le s<3^k$, the unit group has $8·3^k·3^k$ elements, and it is cyclic
exactly when $k=0$.

Source: K. Conrad, [*The Gaussian integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf),
Examples 7.11 and 7.13, pp. 20–21, for the order eight at the first level.
The direct products and their generators at higher levels are derived here. -/
public theorem two_explicit_generators_for_gaussian_units_modulo_every_power_of_three (k : ℕ) :
    let Q := GaussianInt ⧸ Ideal.span {(3:GaussianInt)^(k+1)}
    let m := Ideal.Quotient.mk (Ideal.span {(3:GaussianInt)^(k+1)})
    ∃ a b : Qˣ, a.val=m ⟨1,1⟩ ∧ b.val=m ⟨1,3⟩ ∧ orderOf a=8*3^k ∧ orderOf b=3^k ∧
      Function.Bijective (fun t : Fin (8*3^k) × Fin (3^k) ↦ a^t.1.val*b^t.2.val) ∧
      Nat.card Qˣ=8*3^k*3^k ∧ (IsCyclic Qˣ ↔ k=0) := by
  classical
  obtain ⟨A',B',pa,pb⟩ := units k; let a := A'.unit; let b := B'.unit
  have powers (t : exps k) : (a^t.1.val*b^t.2.val).val=code k t := by
    simp only [code,word,prod,map_mul,map_pow,Units.val_mul,Units.val_pow_eq_pow_val,
      A'.unit_spec,B'.unit_spec,a,b]
  have bij : Function.Bijective (fun t : exps k ↦ a^t.1.val*b^t.2.val) := by
    constructor
    · intro x y E; apply inject k
      exact (powers x).symm.trans ((congrArg Units.val E).trans (powers y))
    · intro v; obtain ⟨z,Z⟩ := Ideal.Quotient.mk_surjective v.val
      obtain ⟨t,T⟩ := generate k z (classNonzero (Z.symm ▸ v.isUnit))
      exact ⟨t,Units.ext ((powers t).trans (T.trans Z))⟩
  let _ : NeZero (8*3^k) := ⟨by positivity⟩; let _ : NeZero (3^k) := ⟨by positivity⟩
  have ap : a^(8*3^k)=1 := Units.ext (by simpa [a,A'.unit_spec] using pa)
  have bp : b^(3^k)=1 := Units.ext (by simpa [b,B'.unit_spec] using pb)
  have ao : orderOf a=8*3^k := (orderOf_eq_iff (by positivity)).mpr ⟨ap,by
    intro n N P H; have E : ((⟨n,N⟩,0):exps k)=(0,0) := bij.1 (by simp [H])
    have h := congrArg (fun t : exps k ↦ t.1.val) E; change n=0 at h; omega⟩
  have bo : orderOf b=3^k := (orderOf_eq_iff (by positivity)).mpr ⟨bp,by
    intro n N P H; have E : ((0,⟨n,N⟩):exps k)=(0,0) := bij.1 (by simp [H])
    have h := congrArg (fun t : exps k ↦ t.2.val) E; change n=0 at h; omega⟩
  have card := (Nat.card_congr (Equiv.ofBijective _ bij)).symm
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin] at card
  refine ⟨a,b,A'.unit_spec,B'.unit_spec,ao,bo,bij,card,?_⟩
  let _ := Finite.of_surjective _ bij.2
  rw [isCyclic_iff_exists_orderOf_eq_natCard,card]; constructor
  · rintro ⟨g,H⟩; obtain ⟨t,rfl⟩ := bij.2 g
    have D : orderOf (a^t.1.val*b^t.2.val)∣8*3^k := orderOf_dvd_iff_pow_eq_one.mpr (by
      rw [mul_pow,pow_right_comm,ap,one_pow,one_mul,pow_right_comm,
        show b^(8*3^k)=1 by rw [mul_comm,pow_mul,bp,one_pow],one_pow])
    rw [H] at D; have le := Nat.le_of_dvd (by positivity : 0<8*3^k) D
    by_contra! N; have gt : 1<3^k := Nat.one_lt_pow (by omega) (by decide)
    nlinarith [Nat.mul_lt_mul_of_pos_left gt (by positivity : 0<8*3^k)]
  · rintro rfl; exact ⟨a,by simpa using ao⟩

end MetaMathlibExt
