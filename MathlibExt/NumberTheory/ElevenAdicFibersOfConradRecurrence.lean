/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Every congruence fiber at −241 of an integer recurrence -/

namespace MetaMathlibExt
private local instance conradRecurrenceElevenPrime : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev R := Zsqrtd (-2)
private def w : R := ⟨0,1⟩
private def a : R := ⟨1,1⟩
private def b : R := ⟨1,-11⟩
private lemma sqw : w^2= -2 := by decide
private lemma bval : b=1+11*(-w) := by decide
private lemma fifth : a^5=b := by decide
private def u (n : ℕ) := (a^n).re
private lemma initial (v : ℕ → ℤ) (V0 : v 0 = 1) (V1 : v 1 = 1) (H : ∀ n, v (n + 2) =
    2 * v (n + 1) - 3 * v n) : v = u := by
  funext n;induction n using Nat.twoStepInduction with
  | zero => exact V0
  | one => exact V1
  | more n ih j =>
    rw [H,ih,j];dsimp only [u]
    have e : a^(n+2)=(2:R)*a^(n+1)-3*a^n := by
      rw [pow_add a n 2,show a^2=2*a-3 by decide,pow_succ];ring
    rw [e];simp only [Zsqrtd.re_sub,
        Zsqrtd.re_mul];change _=2*(a^(n+1)).re+(-2)*0*(a^(n+1)).im-(3*(a^n).re+(-2)*0*(a^n).im);ring
private lemma tay (x : R) (n : ℕ) : ∃ z : R,(1+x)^n=1+n*x+(n.choose 2:R)*x^2+x^3*z := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨z,Z⟩ := ih;refine ⟨z*(1+x)+n.choose 2,?_⟩;rw [pow_succ,Z,Nat.choose_succ_succ' n 1,
        Nat.choose_one_right];push_cast;ring
private lemma block (n : ℕ) : ∃ z : R,b^n=1-11*n*w+121*(-2*(n.choose 2:R))+1331*z := by
  obtain ⟨z,Z⟩ := tay (-11*w) n;refine ⟨(-w)^3*z,?_⟩
  rw [show b=1+-11*w by decide,Z];linear_combination (121*(n.choose 2:R))*sqw
private lemma lift (k : ℕ) : ∃ z : R,b^(11^(k+1))=1+(11:R)^(k+2)*(11-w+121*z) := by
  induction k with
  | zero =>
    let z := b^11
    let v : R := ⟨(((z.re-1)/121)-11)/121,((z.im/121)+1)/121⟩;exact ⟨v,by decide +revert⟩
  | succ k ih =>
    obtain ⟨z,Z⟩ := ih;let t : R := 11^k;let W : R := 11-w+121*z
    have A : b^(11^(k+1))=1+121*t*W := by rw [Z];dsimp [t,W];ring
    obtain ⟨u,U⟩ := tay (121*t*W) 11
    refine ⟨z+5*t*W^2+11*t^2*W^3*u,?_⟩
    rw [show 11^(k+1+1)=(11^(k+1):ℕ)*11 by ring,pow_mul,A,U,show Nat.choose 11 2=55 by decide]
    dsimp only [W,t];push_cast;ring
private lemma jump (k x m : ℕ) : ∃ z : R,
    b^(x+11^(k+1)*m)-b^x=(11:R)^(k+2)*(m*(11-22*x-w)+121*z) := by
  obtain ⟨z,Z⟩ := lift k;obtain ⟨y,Y⟩ := block x;let T : R := 11^k;let M : R := 11-w+121*z
  have F : b^(11^(k+1))=1+121*T*M := by rw [Z];dsimp [T,M];ring
  obtain ⟨u,U⟩ := tay (121*T*M) m
  let Q : R := (m.choose 2:R)*M^2+121*T*M^3*u
  have J : (b^(11^(k+1)))^m-1=121*T*(m*M+121*T*Q) := by rw [F,U];dsimp [Q];ring
  let K : R := -2*(x.choose 2:R)+11*y
  have B : b^x=1-11*x*w+121*K := by rw [Y];dsimp [K];ring
  refine ⟨(b^x)*T*Q+(m:R)*(z-(x:R)*w-11*x*w*z+K*M),?_⟩
  rw [pow_add,pow_mul,show b^x*(b^(11^(k+1)))^m-b^x=b^x*((b^(11^(k+1)))^m-1) by ring,J,B]
  dsimp only [M,T];linear_combination (11^(k+2):R)*11*x*m*sqw
private def f (x : ℕ) : ℤ := ((b^x).re+241)/121
private def g (x : ℕ) : ℤ := ((a*b^x).re+241)/11
private lemma data0 (x : ℕ) : ∃ z : ℤ, (b^x).re+241=121*(2+x-x^2+11*z) := by
  obtain ⟨z,Z⟩ := block x;have eq := congrArg Zsqrtd.re Z
  have C : (x.choose 2:ℤ)*2=(x:ℤ)*((x:ℤ)-1) := by
    cases x with
    | zero => simp
    | succ x =>
      have H := congrArg (Nat.cast : ℕ → ℤ)
          (Nat.add_one_mul_choose_eq x 1)
      rw [Nat.choose_one_right] at H;push_cast at H ⊢;linear_combination -H
  refine ⟨z.re,?_⟩;simp only [Zsqrtd.re_add,Zsqrtd.re_sub,Zsqrtd.re_mul,Zsqrtd.im_mul,
      Zsqrtd.re_neg,Zsqrtd.im_neg,Zsqrtd.re_natCast,Zsqrtd.im_natCast,Zsqrtd.re_one,
      Zsqrtd.re_ofNat,Zsqrtd.im_ofNat,w] at eq;linear_combination eq-121*C
private lemma data1 (x : ℕ) : ∃ z : ℤ,(a*b^x).re+241=11*(22+2*x+11*z) := by
  obtain ⟨z,Z⟩ := block x;refine ⟨-2*(x.choose 2:ℤ)+11*(z.re-2*z.im),?_⟩;rw [Z];simp only [a,w,
      Zsqrtd.re_add,Zsqrtd.re_sub,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.im_add,Zsqrtd.im_sub,
      Zsqrtd.re_neg,Zsqrtd.im_neg,Zsqrtd.re_natCast,Zsqrtd.im_natCast,Zsqrtd.re_one,
      Zsqrtd.re_ofNat,Zsqrtd.im_ofNat,Zsqrtd.im_one];ring
private lemma fSpec (x : ℕ) : 121*f x=(b^x).re+241 := by
  obtain ⟨z,Z⟩ := data0 x;dsimp [f];rw [Z];omega
private lemma gSpec (x : ℕ) : 11*g x=(a*b^x).re+241 := by
  obtain ⟨z,Z⟩ := data1 x;unfold g;rw [Z];omega
private lemma gf (k x m : ℕ) : ∃ q : ℤ,f (x+11^(k+1)*m)=f x+(11:ℤ)^(k+1)*(m*(1-2*x)+11*q) := by
  obtain ⟨z,Z⟩ := jump k x m;refine ⟨z.re,?_⟩
  have E := congrArg Zsqrtd.re Z;rw [show (11:R)^(k+2)=(((11:ℤ)^(k+2):ℤ):R) by push_cast;rfl] at E
  simp only [Zsqrtd.re_sub,Zsqrtd.re_add,Zsqrtd.re_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
      Zsqrtd.im_natCast,Zsqrtd.re_natCast,Zsqrtd.re_ofNat,Zsqrtd.im_ofNat,w] at E
  apply (mul_right_inj' (by decide : (121:ℤ)≠0)).mp; rw [fSpec];linear_combination E - fSpec x
private lemma gg (k x m : ℕ) : ∃ q : ℤ,g (x+11^(k+1)*m)=g x+(11:ℤ)^(k+1)*(2*m+11*q) := by
  obtain ⟨z,Z⟩ := jump k x m;refine ⟨m*(1-2*x)+11*(z.re-2*z.im),?_⟩
  have E := congrArg (fun v : R ↦
      (a*v).re) Z;rw [show (11:R)^(k+2)=(((11:ℤ)^(k+2):ℤ):R) by push_cast;rfl] at E
  simp only [mul_sub,Zsqrtd.re_sub,Zsqrtd.re_add,Zsqrtd.re_mul,Zsqrtd.im_sub,Zsqrtd.im_add,
      Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,Zsqrtd.im_natCast,Zsqrtd.re_natCast,
      Zsqrtd.re_ofNat,Zsqrtd.im_ofNat,w,a] at E
  apply (mul_right_inj' (by decide : (11:ℤ)≠0)).mp;rw [gSpec];have G := gSpec x;simp only [a,
      Zsqrtd.re_mul] at G ⊢;linear_combination E-G
private lemma mf (n : ℕ) : 11∣f n ↔ n%11=2 ∨ n%11=10 := by
  obtain ⟨z,Z⟩ := data0 n;have E : f n=2+n-n^2+11*z := by linarith only [fSpec n,Z]
  rw [E];have R : ∀ i : ZMod 11, 2+i-i^2=0 ↔ i=2 ∨ i=10 := by decide
  have K := R n;have zero (t : ℤ) : (t:ZMod 11)=0 ↔ (11:ℤ)∣t := ZMod.intCast_zmod_eq_zero_iff_dvd ..
  rw [← zero];push_cast;rw [show (11:ZMod 11)=0 by decide,zero_mul,add_zero,
      K];simp only [← (ZMod.val_injective 11).eq_iff (a:=(n:ZMod 11)) (b:=2),
      ← (ZMod.val_injective 11).eq_iff (a:=(n:ZMod 11)) (b:=10)];rfl
private lemma mg (n : ℕ) : 11∣g n ↔ n%11=0 := by
  obtain ⟨z,Z⟩ := data1 n;have E : g n=22+2*n+11*z := by linarith only [gSpec n,Z]
  omega
private lemma lifts (F D : ℕ → ℤ) (r : ℕ) (R : r < 11) (root : ∀ n, n % 11 = r → 11 ∣ F n)
    (reg : ∀ x, x % 11 = r → ((D x : ℤ) : ZMod 11) ≠ 0)
    (J : ∀ k x m : ℕ, ∃ q : ℤ,F (x+11^(k+1)*m)=F x+(11:ℤ)^(k+1)*(m*D x+11*q)) :
    ∃ b : ℕ → ℕ,b 0=r ∧ (∀ k, b k<11^(k+1)) ∧
      (∀ k, b (k+1)%11^(k+1)=b k) ∧ ∀ k n,n%11=r → ((11:ℤ)^(k+1)∣F n ↔ n%11^(k+1)=b k) := by
  classical
  let good (k x : ℕ) := x<11^(k+1) ∧ x%11=r ∧ (11:ℤ)^(k+1)∣F x
  have step (k x : ℕ) (g : good k x) : ∃ y,good (k+1) y ∧ y%11^(k+1)=x ∧
      ∀ n, n%11^(k+1)=x → ((11:ℤ)^(k+1+1)∣F n ↔ n%11^(k+1+1)=y) := by
    let M : ℕ := 11^(k+1);have mp : 0<M := by positivity
    obtain ⟨L,m11,q,Q⟩ := g
    let c : ZMod 11 := -(q:ZMod 11)/(D x:ZMod 11);have unit := reg x m11
    change x<M at L;let y := x+M*c.val;have md : 11∣M := dvd_pow_self _ (by omega)
    have corr (j : ℕ) : ((11:ℤ)^(k+1+1)∣F (x+M*j)) ↔ (j:ZMod 11)=c := by
      obtain ⟨z,Z⟩ := J k x j;rw [Z,Q,pow_succ,← mul_add,Int.mul_dvd_mul_iff_left
          (by positivity : (11:ℤ)^(k+1)≠0)]
      have zero (t : ℤ) : (11:ℤ)∣t ↔ (t:ZMod 11)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd t 11).symm
      rw [zero];push_cast;rw [show (11:ZMod 11)=0 by decide,zero_mul,
          add_zero];dsimp [c];rw [eq_div_iff unit];constructor <;> intro h <;> linear_combination h
    have Y : y<M*11 := by
      dsimp [y];have U := Nat.mul_le_mul_left M (show c.val+1≤11 from
          ZMod.val_lt c);rw [Nat.mul_add_one] at U;omega
    have rem : y%M=x := by dsimp [y];simp [Nat.mod_eq_of_lt L]
    have rootY := (corr c.val).mpr (ZMod.natCast_zmod_val c)
    refine ⟨y,⟨by exact (show y<11^(k+1+1) by rw [pow_succ];exact Y),
        by rw [← Nat.mod_mod_of_dvd y md,rem,m11],rootY⟩,rem,?_⟩
    intro n N;let j := n/M;have E : n=x+M*j := by dsimp [j];rw [← N,Nat.mod_add_div]
    have dj : ((j:ZMod 11)=c) ↔ j%11=c.val := by rw [← (ZMod.val_injective 11).eq_iff];rfl
    conv_lhs => rw [E]
    rw [corr,dj];have div : n%(M*11)=x+M*(j%11) := by
      calc n%(M*11) = (x+M*(j%11)+(M*11)*(j/11))%(M*11) :=
          by congr 1;rw [E];linear_combination M*(Nat.mod_add_div j 11).symm
           _ = x+M*(j%11) := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt];have U :=
               Nat.mul_le_mul_left M (Nat.mod_lt j (by decide : 0<11));rw [Nat.mul_succ] at U;omega
    change _ ↔ n%(M*11)=x+M*c.val;rw [div,Nat.add_left_cancel_iff,Nat.mul_right_inj mp.ne']
  have init : good 0 r := by
    refine ⟨by simpa using R,Nat.mod_eq_of_lt R,?_⟩;simpa using root r (Nat.mod_eq_of_lt R)
  let b : (n : ℕ) → {v // good n v} := Nat.rec ⟨r,init⟩ (fun n z ↦ ⟨(step n z z.prop).choose,
      (step n z z.prop).choose_spec.1⟩)
  have st (k : ℕ) := (step k (b k).val (b k).prop).choose_spec.2
  refine ⟨fun k ↦ (b k).val,rfl,fun k ↦ (b k).prop.1,fun k ↦ (st k).1,?_⟩
  intro k;induction k with
  | zero => intro n N;change (11:ℤ)^1∣F n ↔ n%11^1=r; simp only [pow_one,N,iff_true];exact root n N
  | succ k ih =>
    intro n R;by_cases T : n%11^(k+1)=(b k).val
    · exact (st k).2 n T
    · apply iff_of_false (fun d ↦ T ((ih n R).mp ((pow_dvd_pow 11 (by omega : k+1≤k+1+1)).trans d)))
      intro h;apply T;have G : (b (k+1)).val%11^(k+1)=(b k).val := (st k).1
      change n%11^(k+1+1)=(b (k+1)).val at h;rw [← G,← h,Nat.mod_mod_of_dvd _ (pow_dvd_pow 11
          (by omega : k+1≤k+1+1))]
private lemma padic (b : ℕ → ℕ) (L : ∀ k, b k < 11 ^ (k + 1)) (coh : ∀ k, b (k + 1) % 11 ^ (k + 1) =
    b k) :
    ∃ z : ℤ_[11],∀ k,(PadicInt.toZModPow (k+1) z).val=b k := by
  let f : ℕ → ℤ := fun k ↦ (b (k-1):ℤ)
  have H (k : ℕ) : (11:ℤ)^k∣f (k+1)-f k := by
    cases k with
    | zero => simp
    | succ k =>
      dsimp [f]
      have D : b k ≡ b (k+1) [MOD 11^(k+1)] := by change _%_=_%_;rw [coh,Nat.mod_eq_of_lt (L k)]
      exact_mod_cast Nat.modEq_iff_dvd.mp D
  let z := PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f 11 H)
  refine ⟨z,fun k ↦ ?_⟩;rw [show PadicInt.toZModPow (k+1) z=(f (k+1):ZMod (11^(k+1))) from
      PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f 11 H _];dsimp [f];simp [ZMod.val_natCast,
      Nat.mod_eq_of_lt (L k)]
private lemma firstDigit (b : ℕ → ℕ) (r : ℕ) (B : b 0 = r) (R : r < 11) (H : ∀ k,
    b (k + 1) % 11 ^ (k + 1) = b k) (k : ℕ) : b k % 11 = r := by
  induction k with
  | zero => rw [B,Nat.mod_eq_of_lt R]
  | succ k ih => rw [← Nat.mod_mod_of_dvd (b (k+1)) (dvd_pow_self 11 (by omega : k+1≠0)),H,ih]
private lemma norm0 (x k : ℕ) : (11:ℤ)^(k+2)∣u (5*x)+241 ↔ (11:ℤ)^k∣f x := by
  rw [u,pow_mul,fifth,← fSpec,pow_add,show (11:ℤ)^2=121 by decide,mul_comm _ 121,
      Int.mul_dvd_mul_iff_left (by decide : (121:ℤ)≠0)]
private lemma norm1 (x k : ℕ) : (11:ℤ)^(k+1)∣u (5*x+1)+241 ↔ (11:ℤ)^k∣g x := by
  rw [u,pow_succ' a (5*x),pow_mul,fifth,← gSpec,pow_succ',Int.mul_dvd_mul_iff_left
      (by decide : (11:ℤ)≠0)]
private lemma residues (x r : ℕ) (R : r < 5) : (11 : ℤ) ∣ u (5 * x + r) + 241 ↔ r = 0 ∨ r = 1 := by
  obtain ⟨z,Z⟩ := block x;
  have B : ∃ z : Zsqrtd (-2),b^x=1+11*z := ⟨-x*w-22*(x.choose 2:ℤ)+121*z,by rw [Z];push_cast;ring⟩
  obtain ⟨t,T⟩ := B;have E : u (5*x+r)=(a^r).re+11*(t*a^r).re := by
    dsimp only [u];rw [pow_add,pow_mul,fifth,T,add_mul,one_mul,mul_assoc,Zsqrtd.re_add,
        Zsqrtd.re_mul];change _+ (11*_+(-2)*0*_)=_;ring
  rw [E];have red (c a : ℤ) : 11∣c+11*a+241 ↔ 11∣c+241 := by omega
  rw [red];interval_cases r <;> decide
private lemma cnt (r c M N : ℕ) (R : r < 5) (C : c < M) :
    ((Finset.range (5*(M*N))).filter (fun n ↦ n%5=r ∧ n/5%M=c)).card=N := by
  let h (j : ℕ) := 5*(c+M*j)+r
  have E : (Finset.range (5*(M*N))).filter (fun n ↦ n%5=r ∧ n/5%M=c)=(Finset.range N).image h := by
    ext n;simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_range];constructor
    · rintro ⟨l,a,b⟩;let j := n/5/M;have S : n/5=c+M*j := by rw [← b,Nat.mod_add_div]
      refine ⟨j,(Nat.div_lt_iff_lt_mul (by omega : 0<M)).mpr ?_,?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by decide : 0<5)];nlinarith only [l]
      · dsimp only [h];rw [← S,← a];omega
    · rintro ⟨j,J,rfl⟩;have U := Nat.mul_le_mul_left M (Nat.succ_le_of_lt J);rw [Nat.mul_succ] at U
      have D : (5*(c+M*j)+r)/5=c+M*j := by omega
      dsimp only [h];rw [D,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt C];omega
  have inj : Function.Injective h := by
    intro i j e;dsimp only [h] at e;have H : M*i=M*j := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) H
  rw [E,Finset.card_image_of_injective _ inj,Finset.card_range]
private lemma branches : ∃ B C : ℕ → ℕ, B 0=10 ∧ C 0=0 ∧
    (∀ k,B k<11^(k+1)) ∧ (∀ k,C k<11^(k+1)) ∧
    (∀ k,B (k+1)%11^(k+1)=B k) ∧ (∀ k,C (k+1)%11^(k+1)=C k) ∧
    (∀ k n,(11:ℤ)^(k+1)∣f n ↔ n%11^(k+1)=2 ∨ n%11^(k+1)=B k) ∧
    ∀ k n,(11:ℤ)^(k+1)∣g n ↔ n%11^(k+1)=C k := by
  let D (x : ℕ) : ℤ := 1-2*x
  have reg (r : ℕ) (R : r=2 ∨ r=10) (n : ℕ) (N : n%11=r) : (D n:ZMod 11)≠0 := by
    have E : (n:ZMod 11)=(r:ZMod 11) := by
      apply ZMod.val_injective 11;rw [ZMod.val_natCast,ZMod.val_natCast,N]
      rcases R with rfl|rfl <;> decide
    dsimp only [D];push_cast;rw [E];rcases R with rfl|rfl <;> decide
  obtain ⟨A,A0,AL,AT,AF⟩ := lifts f D 2 (by decide) (fun n N ↦ (mf n).mpr (Or.inl N))
      (reg 2 (Or.inl rfl)) gf
  obtain ⟨B,B0,BL,BT,BF⟩ := lifts f D 10 (by decide) (fun n N ↦ (mf n).mpr (Or.inr N))
      (reg 10 (Or.inr rfl)) gf
  obtain ⟨C,C0,CL,CT,CF⟩ := lifts g (fun _ ↦ 2) 0 (by decide) (fun n ↦ (mg n).mpr) (fun _ _ ↦
      by decide) (fun k x m ↦ by simpa only [mul_comm (m:ℤ) 2] using gg k x m)
  have A2 (k : ℕ) : A k=2 := by
    have E := (AF k 2 (by decide)).mp (by rw [show f 2=0 by decide];exact dvd_zero _)
    have Lt : 2<11^(k+1) := by
      have H := Nat.pow_le_pow_right (by decide : 0<11) (by omega : 1≤k+1);omega
    rw [Nat.mod_eq_of_lt Lt] at E;exact E.symm
  refine ⟨B,C,B0,C0,BL,CL,BT,CT,?_,?_⟩
  · intro k n;let M := 11^(k+1);have dv : 11∣M := dvd_pow_self _ (by omega)
    have rem := Nat.mod_mod_of_dvd n dv
    constructor
    · intro H;have M0 := (mf n).mp ((dvd_pow_self 11 (by omega : k+1≠0)).trans H);rcases M0 with l|r
      · exact Or.inl (((AF k n l).mp H).trans (A2 k))
      · exact Or.inr ((BF k n r).mp H)
    · rintro (A|H)
      · exact (AF k n (by change n%M=2 at A;rw [← rem,A])).mpr (A.trans (A2 k).symm)
      · apply (BF k n (by change n%M=B k at H;rw [← rem,H,firstDigit B 10 B0 (by decide) BT])).mpr H
  · intro k n;constructor
    · intro H;exact (CF k n ((mg n).mp ((dvd_pow_self 11 (by omega : k+1≠0)).trans H))).mp H
    · intro E;apply (CF k n (by rw [← Nat.mod_mod_of_dvd n (dvd_pow_self 11 (by omega : k+1≠0)),E,
        firstDigit C 0 C0 (by decide) CT])).mpr E
private lemma medium (n : ℕ) : (121:ℤ)∣u n+241 ↔ n%5=0 ∨ (n%5=1 ∧ n/5%11=0) := by
  let x := n/5;let r := n%5;have E : n=5*x+r := by dsimp [x,r];omega
  have h (z : ℕ) (Z : z<5) (e : n=5*x+z) (H : 121∣u n+241) : z=0 ∨ z=1 := (residues x z Z).mp (e ▸
      (show (11:ℤ)∣u n+241 from (by decide : (11:ℤ)∣121).trans H))
  constructor
  · intro H;rcases h r (Nat.mod_lt n (by decide : 0<5)) E H with R|R
    · exact Or.inl R
    · right;refine ⟨R,?_⟩;rw [E,R] at H;exact (mg x).mp ((norm1 x 1).mp H)
  · rintro (H|⟨H,I⟩)
    · change r=0 at H;rw [E,H,add_zero];exact (norm0 x 0).mpr (by simp)
    · change r=1 at H;rw [E,H];exact (norm1 x 1).mpr ((mg x).mpr I)
private lemma big (B C : ℕ → ℕ) (F : ∀ k n, (11 : ℤ) ^ (k + 1) ∣ f n ↔ n % 11 ^ (k + 1) =
    2 ∨ n % 11 ^ (k + 1) = B k)
    (G : ∀ k n, (11 : ℤ) ^ (k + 1) ∣ g n ↔ n % 11 ^ (k + 1) = C k) (k n : ℕ) :
    (11:ℤ)^(k+3)∣u n+241 ↔ (n%5=0 ∧ (n/5%11^(k+1)=2 ∨ n/5%11^(k+1)=B k)) ∨ (n%5=1 ∧
        n/5%11^(k+2)=C (k+1)) := by
  let x := n/5;let r := n%5;have E : n=5*x+r := by dsimp [x,r];omega
  constructor
  · intro H;have S := (dvd_pow_self (11:ℤ) (by omega : k+3≠0)).trans H
    have R := (residues x r (by exact Nat.mod_lt n (by decide : 0<5))).mp (E ▸ S);rcases R with R|R
    · left;refine ⟨R,?_⟩;rw [E,R,add_zero] at H;exact (F k x).mp ((norm0 x (k+1)).mp H)
    · right;refine ⟨R,?_⟩;rw [E,R] at H;exact (G (k+1) x).mp ((norm1 x (k+2)).mp H)
  · rintro (⟨R,H⟩|⟨R,H⟩)
    · change r=0 at R;rw [E,R,add_zero];exact (norm0 x (k+1)).mpr ((F k x).mpr H)
    · change r=1 at R;rw [E,R];exact (norm1 x (k+2)).mpr ((G (k+1) x).mpr H)
private lemma countBig (B C : ℕ → ℕ) (BL : ∀ k, B k < 11 ^ (k + 1)) (CL : ∀ k, C k < 11 ^ (k + 1))
    (B0 : ∀ k, B k % 11 = 10) (k : ℕ) :
    let T := Finset.range (5*11^(k+3));(T.filter fun n ↦ (n%5=0 ∧
        (n/5%11^(k+1)=2 ∨ n/5%11^(k+1)=B k)) ∨ (n%5=1 ∧ n/5%11^(k+2)=C (k+1))).card=253 := by
  intro T;let P (c n : ℕ) := n%5=0 ∧ n/5%11^(k+1)=c;let Q (n : ℕ) := n%5=1 ∧ n/5%11^(k+2)=C (k+1)
  let A := T.filter (P 2);let D := T.filter (P (B k));let E := T.filter Q
  have BA : B k≠2 := fun h ↦ by have j := B0 k;rw [h] at j;contradiction
  have dis : Disjoint A D := Finset.disjoint_left.mpr (fun n a b ↦ BA (((Finset.mem_filter.mp
      b).2.2).symm.trans (Finset.mem_filter.mp a).2.2))
  have dis2 : Disjoint (A∪D) E := by
    apply Finset.disjoint_left.mpr;intro n h e;have Z := (Finset.mem_filter.mp e).2.1
    rcases Finset.mem_union.mp h with a|d
    · have L := (Finset.mem_filter.mp a).2.1;omega
    · have L := (Finset.mem_filter.mp d).2.1;omega
  have eq : T.filter (fun n ↦ (n%5=0 ∧ (n/5%11^(k+1)=2 ∨ n/5%11^(k+1)=B k)) ∨ Q n)=(A∪D)∪E := by
    ext n;dsimp only [A,D,E,P,Q];simp only [Finset.mem_filter,Finset.mem_union];tauto
  rw [eq,Finset.card_union_of_disjoint dis2,Finset.card_union_of_disjoint dis]
  have H (c : ℕ) (L : c<11^(k+1)) : (T.filter (P c)).card=121 := by
    dsimp only [T,P];rw [show 11^(k+3)=(11^(k+1):ℕ)*121 by ring]
    exact cnt 0 c _ _ (by decide) L
  have F : E.card=11 := by
    dsimp only [E,Q,T];rw [show 11^(k+3)=(11^(k+2):ℕ)*11 by ring];exact cnt 1 _ _ _ (by decide)
        (CL (k+1))
  rw [H 2 (by have h := Nat.pow_le_pow_right (by decide : 0<11) (by omega : 1≤k+1);omega),
      H _ (BL k),F]

/-- **All eleven-adic congruence fibers of the Conrad recurrence at minus 241.**
Let $v_0=v_1=1$ and $v_{n+2}=2v_{n+1}-3v_n$, and count the $n$ with $11^j\mid v_n+241$. Modulo
$11^{k+3}$, only indices $5x$ and $5x+1$ occur. The first has two simple branches modulo $11^{k+1}$,
and the second one branch modulo $11^{k+2}$. This gives 253 classes per interval of length
$5\cdot11^{k+3}$, compared with 22 and 132 at the first two precisions.

Source: K. Conrad, [*Strassmann’s theorem and an application*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/strassmannapplication.pdf),
§6, pp. 12–13, and Appendix B, pp. 14–15. Conrad identifies the three local roots;
the full congruence fibers and their counts are derived here. In this comparison,
the integer level sets are taken as known. -/
public theorem all_eleven_adic_congruence_fibers_of_the_conrad_recurrence_at_minus_241
    (v : ℕ → ℤ) (V0 : v 0 = 1) (V1 : v 1 = 1) (H : ∀ n, v (n + 2) = 2 * v (n + 1) - 3 * v n) :
    letI recurrenceElevenPrime : Fact (Nat.Prime 11) := ⟨by decide⟩
    let hits (k : ℕ) := (Finset.range (5*11^k)).filter fun n ↦ (11:ℤ)^k∣v n+241
    (hits 1).card=22 ∧ (hits 2).card=132 ∧ ∃ α β : ℤ_[11],
      (PadicInt.toZModPow 1 α).val=10 ∧ (PadicInt.toZModPow 1 β).val=0 ∧
      ∀ k : ℕ, (hits (k+3)).card=253 ∧ ∀ n : ℕ,
        ((11:ℤ)^(k+3)∣v n+241) ↔
          (n%5=0 ∧ (n/5%11^(k+1)=2 ∨ n/5%11^(k+1)=(PadicInt.toZModPow (k+1) α).val)) ∨
          (n%5=1 ∧ n/5%11^(k+2)=(PadicInt.toZModPow (k+2) β).val) := by
  have E := initial v V0 V1 H;subst v;intro hits
  obtain ⟨B,C,B0,C0,BL,CL,BT,CT,F,G⟩ := branches
  obtain ⟨α,AL⟩ := padic B BL BT;obtain ⟨β,BE⟩ := padic C CL CT
  have one (n : ℕ) : (11:ℤ)^1∣u n+241 ↔ n%5=0 ∨ n%5=1 := by
    have R := residues (n/5) (n%5) (Nat.mod_lt _
        (by decide));rw [show 5*(n/5)+n%5=n by omega] at R;simpa only [pow_one] using R
  have c1 : hits 1=(Finset.range 55).filter fun n ↦ n%5=0 ∨ n%5=1 := by
    ext n;simp only [hits,Finset.mem_filter,Finset.mem_range,one];rfl
  have c2 : hits 2=(Finset.range 605).filter fun n ↦ n%5=0 ∨ n%5=1 ∧ n/5%11=0 := by
    ext n;simp only [hits,Finset.mem_filter];change (n∈Finset.range 605 ∧ (121:ℤ)∣u n+241) ↔
        _;rw [medium]
  refine ⟨c1 ▸ (by decide +kernel),c2 ▸ (by decide +kernel),α,β,(AL 0).trans B0,(BE 0).trans C0,?_⟩
  intro k;have K := big B C F G k;constructor
  · have setEq : hits (k+3)=(Finset.range (5*11^(k+3))).filter (fun n ↦ (n%5=0 ∧
      (n/5%11^(k+1)=2 ∨ n/5%11^(k+1)=B k)) ∨ n%5=1 ∧ n/5%11^(k+2)=C (k+1)) := by
      ext n;simp only [hits,Finset.mem_filter,K]
    rw [setEq];exact countBig B C BL CL (firstDigit B 10 B0 (by decide) BT) k
  · intro n;rw [AL k,BE (k+1)];exact K n

end MetaMathlibExt
