/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import MathlibExt.RingTheory.MonogenicDiscriminant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CubicDyadicUnits
open Polynomial NumberField Module
open scoped Matrix

private noncomputable def pol (R : Type*) [CommRing R] : R[X] := X^3+5*X-1
/-- The cubic field obtained by adjoining a root of the cubic with coefficients 1, 0, 5, −1. -/
public abbrev K := AdjoinRoot (X^3+5*X-1 : ℚ[X])
private lemma mon (R : Type*) [CommRing R] [Nontrivial R] : (pol R).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> unfold pol <;> compute_degree!
private lemma deg (R : Type*) [CommRing R] [Nontrivial R] : (pol R).natDegree=3 := by
  unfold pol; compute_degree!
private lemma irr : Irreducible (pol ℤ) := by
  let p2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) (pol ℤ) (mon ℤ)
  simp only [pol,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,
    Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_ofNat]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc]; have hdeg : (X^3+5*X-1 : (ZMod 2)[X]).natDegree=3 := deg _
    rw [hdeg]; decide
  · intro x; simp only [IsRoot,eval_sub,eval_add,eval_mul,eval_one,eval_pow,eval_X,eval_ofNat]
    exact (by decide +kernel : ∀ z : ZMod 2,z^3+5*z-1≠0) x
@[expose] public local instance cubicIrred : Fact (Irreducible (X^3+5*X-1 : ℚ[X])) := by
  constructor
  simpa [pol] using ((mon ℤ).irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp irr
@[expose] public local instance cubicField : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis' (show (X^3+5*X-1 : ℚ[X]).Monic by
    apply monic_of_natDegree_le_of_coeff_eq_one 3 <;> compute_degree!)).finite
private noncomputable def t : K := AdjoinRoot.root _
private lemma cube : t^3=1-5*t := by
  have h := AdjoinRoot.mk_self (f:=(X^3+5*X-1:ℚ[X]))
  change AdjoinRoot.mk (X^3+5*X-1:ℚ[X]) (X^3+5*X-1)=0 at h
  rw [map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,AdjoinRoot.mk_X] at h
  change t^3+5*t-1=0 at h; linear_combination h
private lemma intT : IsIntegral ℤ t := ⟨pol ℤ,mon ℤ,by simp [pol,cube]⟩
private noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis' (mon ℚ)
private noncomputable def bas : Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr (deg ℚ))
private lemma basE (i : Fin 3) : bas i=t^i.val := by
  rw [bas,Basis.reindex_apply,pb.basis_eq_pow]; rfl
private def Xv (a b c : ℚ) : Fin 3 → ℚ := ![a,b,c]
private noncomputable def val (a b c : ℚ) : K := (a:K)+b*t+c*t^2
private lemma evalE (a b c : ℚ) : bas.equivFun.symm (Xv a b c)=val a b c := by
  rw [Basis.equivFun_symm_apply,Fin.sum_univ_three]; simp [basE,Xv,val,Algebra.smul_def]
private lemma coord (a b c : ℚ) : bas.equivFun (val a b c)=Xv a b c := by
  rw [←evalE,LinearEquiv.apply_symm_apply]
private lemma cover (x : K) : ∃ a b c : ℚ,x=val a b c := by
  let v := bas.equivFun x; use v 0,v 1,v 2; apply bas.equivFun.injective
  rw [coord]; funext i; fin_cases i <;> rfl
private lemma vt (a b c : ℚ) : val a b c*t=val c (a-5*c) b := by
  unfold val; push_cast; linear_combination (c:K)*cube
private lemma vt2 (a b c : ℚ) : val a b c*t^2=val b (c-5*b) (a-5*c) := by rw [sq,←mul_assoc,vt,vt]
private lemma mat (a b c : ℚ) : Algebra.leftMulMatrix bas (val a b c)=
    !![a,c,b;b,a-5*c,c-5*b;c,b,a-5*c] := by
  ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,basE]; change bas.equivFun (_*t^j.val) i=_
  fin_cases j <;> simp only [pow_zero,pow_one,mul_one,vt,vt2,coord] <;> fin_cases i <;> rfl
private lemma tr (a b c : ℚ) : Algebra.trace ℚ K (val a b c)=3*a-10*c := by
  rw [Algebra.trace_eq_matrix_trace bas,mat,Matrix.trace,Fin.sum_univ_three]
  change a+(a-5*c)+(a-5*c)=_; ring
private def sn {R : Type*} [CommRing R] (a _b c : R) := 3*a-10*c
private def qn {R : Type*} [CommRing R] (a b c : R) := 3*a^2-20*a*c+25*c^2+5*b^2-3*b*c
private def nn {R : Type*} [CommRing R] (a b c : R) :=
  a*(a-5*c)^2-a*(c-5*b)*b-c*b*(a-5*c)+c*(c-5*b)*c+b*b*b-b*(a-5*c)*c
private lemma norm (a b c : ℚ) : Algebra.norm ℚ (val a b c)=nn a b c := by
  rw [Algebra.norm_eq_matrix_det bas,mat,Matrix.det_fin_three]; simp [nn]; ring
private lemma mulVal (a b c d e f : ℚ) : val a b c*val d e f=
    val (a*d+b*f+c*e) (a*e+b*d-5*(b*f+c*e)+c*f) (a*f+b*e+c*d-5*c*f) := by
  unfold val; push_cast; linear_combination ((c:K)*f*t+(b:K)*f+(c:K)*e)*cube
private abbrev O := 𝓞 K
private noncomputable def tO : O := ⟨t,intT⟩
private noncomputable def elem (a b c : ℤ) : O := a+b*tO+c*tO^2
private lemma liftE (a b c : ℤ) : (elem a b c).val=val a b c := by unfold elem val; push_cast; rfl
private lemma mulE (a b c d e f : ℤ) : elem a b c*elem d e f=
    elem (a*d+b*f+c*e) (a*e+b*d-5*(b*f+c*e)+c*f) (a*f+b*e+c*d-5*c*f) := by
  apply Subtype.ext; change (elem a b c).val*(elem d e f).val=(elem _ _ _).val
  simp only [liftE,mulVal]; push_cast; rfl
private lemma gram : Algebra.discr ℤ (fun i : Fin 3 => tO^i.val)= -527 := by
  have trO (a b c : ℤ) : Algebra.trace ℤ O (elem a b c)=sn a b c := by
    apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_trace_int,liftE,tr]; simp [sn]
  let pow3 : Fin 3 → ℤ × ℤ × ℤ := ![(1,0,0),(0,1,0),(0,0,1)]
  have e (i : Fin 3) : tO^i.val=elem (pow3 i).1 (pow3 i).2.1 (pow3 i).2.2 := by
    fin_cases i <;> simp [elem,pow3]
  have m : Algebra.traceMatrix ℤ (fun i : Fin 3 => tO^i.val)=!![3,0,-10;0,-10,3;-10,3,50] := by
    ext i j; rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,e,e,mulE,trO]
    fin_cases i <;> fin_cases j <;> decide +kernel
  rw [Algebra.discr_def,m]; decide +kernel
private lemma rank : Module.finrank ℚ K=3 := pb.finrank.trans (deg ℚ)
private noncomputable def ib : Basis (Fin 3) ℤ O := (RingOfIntegers.basis K).reindex
  (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis (RingOfIntegers.basis K)).symm.trans
    ((RingOfIntegers.rank K).trans rank)))
private lemma span : Algebra.adjoin ℤ ({tO}:Set O)=⊤ := by
  apply Algebra.adjoin_eq_top_of_squarefree_discr ib tO 1 0 527
    (by rw [←Int.squarefree_natAbs]; decide +kernel)
  · rw [gram]; decide
  · intro x; simp
private lemma sur (x : O) : ∃ a b c : ℤ,elem a b c=x := by
  have hx : x∈Algebra.adjoin ℤ ({tO}:Set O) := span ▸ trivial
  induction hx using Algebra.adjoin_induction with
  | mem z hz => obtain rfl : z=tO := hz; exact ⟨0,1,0,by simp [elem]⟩
  | algebraMap a => exact ⟨a,0,0,by simp [elem]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,c,rfl⟩ := hx; obtain ⟨d,e,f,rfl⟩ := hy
    exact ⟨a+d,b+e,c+f,by unfold elem; push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,c,rfl⟩ := hx; obtain ⟨d,e,f,rfl⟩ := hy
    exact ⟨_,_,_,(mulE ..).symm⟩
private lemma inj {a b c d e f : ℤ} (eq : elem a b c = elem d e f) : a=d ∧ b=e ∧ c=f := by
  have h := congrArg (fun x : O => bas.equivFun x.val) eq; rw [liftE,liftE,coord,coord] at h
  exact ⟨Int.cast_injective (α:=ℚ) (congrFun h 0),Int.cast_injective (α:=ℚ) (congrFun h 1),
    Int.cast_injective (α:=ℚ) (congrFun h 2)⟩
private lemma findRoot : ∃ x : ℝ,0≤x ∧ x≤1 ∧ x^3+5*x=1 := by
  let f (x : ℝ) := x^3+5*x
  have e := intermediate_value_Icc (f:=f) (by norm_num : (0:ℝ)≤1) (by fun_prop)
    (show 1∈Set.Icc (f 0) (f 1) by norm_num [f])
  obtain ⟨x,hx,h⟩ := e; exact ⟨x,hx.1,hx.2,h⟩
private noncomputable def α : ℝ := findRoot.choose
private lemma rootE : 0≤α ∧ α≤1 ∧ α^3+5*α=1 := findRoot.choose_spec
private noncomputable def σ : K →+* ℝ := AdjoinRoot.lift (Rat.castHom ℝ) α (by
  change (X^3+5*X-1 : ℚ[X]).eval₂ _ α=0; simp; linarith [rootE.2.2])
private lemma sigmaT : σ t=α := AdjoinRoot.lift_root _
private noncomputable def E : O →+* ℝ := σ.comp (algebraMap O K)
private lemma Eeq (x : O) : E x=σ x.val := rfl
private noncomputable def U : Oˣ := ⟨tO,tO^2+5,by
  apply Subtype.ext; change t*(t^2+5)=1; linear_combination cube,
  by apply Subtype.ext; change (t^2+5)*t=1; linear_combination cube⟩
private lemma big : 1<E U.inv ∧ E U.inv<25/4 := by
  have e : E U.inv=α^2+5 := by
    change E (tO^2+5)=_; rw [map_add,map_pow,map_ofNat,Eeq,show tO.val=t from rfl,sigmaT]
  rw [e]; constructor <;> nlinarith [rootE.1,rootE.2.1,sq_nonneg α]
private lemma degreeEq (x : K) (a b c : ℤ) (e : x = val a b c) :
    x^3-(sn a b c:ℤ)*x^2+(qn a b c:ℤ)*x-(nn a b c:ℤ)=0 := by
  subst x; unfold sn qn nn val; push_cast
  ring_nf
  simp only [show t^6=(1-5*t)^2 by rw [show t^6=(t^3)^2 from pow_mul _ 3 2,cube],
    show t^5=(1-5*t)*t^2 by rw [show t^5=t^3*t^2 from pow_add t 3 2,cube],
    show t^4=(1-5*t)*t by rw [show t^4=t^3*t from pow_succ t 3,cube],cube]
  ring_nf; rw [cube]; ring
private def idx (b c : ℤ) := b^3+5*b*c^2-c^3
private def disc3 (s q n : ℤ) := s^2*q^2-4*q^3-4*s^3*n-27*n^2+18*s*q*n
private lemma identity (a b c : ℤ) : disc3 (sn a b c) (qn a b c) (nn a b c)= -527*(idx b c)^2 := by
  unfold disc3 sn qn nn idx; ring

private lemma eInject : Function.Injective E := fun _ _ h => Subtype.ext (σ.injective h)
private lemma evalUnit (u : Oˣ) (n : ℤ) : E (u^n).val=E u.val^n := by
  have e := congrArg Units.val ((Units.map E.toMonoidHom).map_zpow u n); exact e.trans (by simp)
private lemma normU (u : Oˣ) {a b c : ℤ} (eq : elem a b c = u.val) : nn a b c=1 ∨ nn a b c= -1 := by
  have h := Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ))
  have en : Algebra.norm ℤ u.val=nn a b c := by
    apply Int.cast_injective (α:=ℚ); rw [Algebra.coe_norm_int,←eq,liftE,norm]; simp [nn]
  rwa [en] at h
private lemma gap (u : Oˣ) (lo : 1 < E u.val) (hi : E u.val ≤ 5 / 2) : False := by
  let x := E u.val; obtain ⟨a,b,c,h⟩ := sur u.val
  let S := sn a b c; let Q := qn a b c; let N := nn a b c; let v := (S:ℝ)-x; let l := (Q:ℝ)-x*v
  have cubic := congrArg σ (degreeEq u.val.val a b c
    ((congrArg Subtype.val h).symm.trans (liftE ..)))
  have H : x^3-(S:ℝ)*x^2+Q*x-N=0 := by
    change (σ u.val.val)^3-(sn a b c:ℤ)*(σ u.val.val)^2+(qn a b c:ℤ)*σ u.val.val-(nn a b c:ℤ)=0
    simpa only [map_sub,map_pow,map_mul,map_intCast,map_add,map_zero] using cubic
  have n := normU u h
  have xl : x*l=N := by dsimp [l,v]; linear_combination H
  have D : (disc3 S Q N:ℝ)=(v^2-4*l)*(x^2-v*x+l)^2 := by
    change _=((S-x)^2-4*l)*(x^2-(S-x)*x+l)^2
    have q : (Q:ℝ)=l+x*v := by dsimp [l]; ring
    have s : (S:ℝ)=v+x := by dsimp [v]; ring
    unfold disc3; push_cast; rw [q,s,←xl]; ring
  by_cases z : idx b c=0
  · have nz : Algebra.norm ℚ (val b (-c) 0)=0 := by
      rw [norm]; have h : (b:ℚ)^3+5*b*c^2-c^3=0 := by exact_mod_cast z
      unfold nn; linear_combination h
    have q := Algebra.norm_eq_zero_iff.mp nz
    have T : val 0 0 0=0 := by simp [val]
    have eq := congrArg bas.equivFun (q.trans T.symm); rw [coord,coord] at eq
    have b0 : b=0 := Int.cast_injective (α:=ℚ) (congrFun eq 0)
    have c0 : c=0 := by
      have hh := congrFun eq 1; change ((-c:ℤ):ℚ)=0 at hh
      exact_mod_cast neg_eq_zero.mp (by exact_mod_cast hh : -c=0)
    subst b; subst c; have n' : a^3=1 ∨ a^3= -1 := by simpa [nn,pow_succ,mul_assoc] using n
    have ea : x=a := by change E u.val=_; rw [←h]; simp [elem]
    change 1<x at lo
    have ax : (1:ℤ)<a := by exact_mod_cast (ea ▸ lo : (1:ℝ)<a)
    have cubeLt : (1:ℤ)<a^3 := one_lt_pow₀ ax (by decide)
    omega
  have neg : disc3 S Q N<0 := by
    rw [show disc3 S Q N= -527*(idx b c)^2 from identity ..]; nlinarith [sq_pos_of_ne_zero z]
  have nR : (disc3 S Q N:ℝ)<0 := by exact_mod_cast neg
  have vl : v^2<4*l := by
    by_contra! bad; nlinarith only [D,nR,mul_nonneg (sub_nonneg.mpr bad) (sq_nonneg (x^2-v*x+l))]
  have lp : 0<l := by nlinarith [sq_nonneg v]
  change 1<x at lo; change x≤5/2 at hi
  have one : N=1 := by
    rcases n with e|e
    · exact e
    · have p : (0:ℝ)<N := xl ▸ mul_pos (by linarith) lp
      change nn a b c= -1 at e; change (0:ℝ)<(nn a b c:ℤ) at p; rw [e] at p; norm_num at p
  rw [one,Int.cast_one] at xl
  have lt : l<1 := by nlinarith only [xl,mul_pos (sub_pos.mpr lo) lp]
  have B : -2<v ∧ v<2 := by constructor <;> nlinarith [sq_nonneg (v-2),sq_nonneg (v+2)]
  have sBound : -2≤S ∧ S≤5 := by
    exact_mod_cast (show (-2:ℝ)≤S ∧ (S:ℝ)≤5 by
      dsimp [v] at B; constructor <;> linarith [B.1,B.2])
  have qBound : -6≤Q ∧ Q≤7 := by
    have h₁ := mul_le_mul_of_nonneg_left B.1.le (by linarith : 0≤x)
    have h₂ := mul_le_mul_of_nonneg_left B.2.le (by linarith : 0≤x)
    exact_mod_cast (show (-6:ℝ)≤Q ∧ (Q:ℝ)≤7 by
      dsimp [l] at lp lt; constructor <;> nlinarith only [hi,lp,lt,h₁,h₂])
  have check : ∀ a : Fin 8,∀ b : Fin 14,let s := (a.val:ℤ)-2; let q := (b.val:ℤ)-6
      disc3 s q 1<0 → (527:ℤ)∣disc3 s q 1 → (s=0 ∧ q=5) ∨ (s=5 ∧ q=0) := by decide +kernel
  let i : Fin 8 := ⟨(S+2).toNat,by omega⟩; let j : Fin 14 := ⟨(Q+6).toNat,by omega⟩
  have hh := check i j; dsimp only at hh
  rw [show (i.val:ℤ)-2=S by dsimp [i]; omega,show (j.val:ℤ)-6=Q by dsimp [j]; omega,←one] at hh
  obtain h|h := hh neg ⟨-(idx b c)^2,by change disc3 (sn ..) (qn ..) (nn ..)=_; rw [identity]; ring⟩
  all_goals rw [h.1,h.2,one] at H; norm_num at H
  · nlinarith [pow_pos (by linarith : 0<x) 3]
  · nlinarith [mul_nonneg (sq_nonneg x) (show 0≤5-x by linarith)]
private lemma rep (u : Oˣ) : ∃ s : Bool,∃ n : ℤ,u=(if s then -1 else 1)*U^n := by
  have ne : E u.val≠0 := (u.isUnit.map E).ne_zero
  let sign : Oˣ := if E u.val<0 then -1 else 1
  let y := sign*u
  have pos : 0<E y.val := by
    by_cases h : E u.val<0
    · simp [sign,y,h]
    · simpa [sign,y,h] using lt_of_le_of_ne (le_of_not_gt h) ne.symm
  let a := E U.inv
  obtain ⟨n,lo,hi⟩ := exists_mem_Ico_zpow pos big.1
  let v := U^n*y
  have mul : E U.val*a=1 := by change E U.val*E U.inv=1; rw [←map_mul,U.val_inv,map_one]
  have up : E U.val=a⁻¹ := eq_inv_of_mul_eq_one_left mul
  have ev : E v.val=E y.val/a^n := by
    rw [show v.val=(U^n).val*y.val from rfl,map_mul,evalUnit,up,inv_zpow,div_eq_mul_inv,mul_comm]
  have pa := zpow_pos (zero_lt_one.trans big.1) n
  have l : 1≤E v.val := (one_le_div pa).mpr lo |> fun h => ev ▸ h
  have r : E v.val<a := by
    rw [ev]; apply (div_lt_iff₀ pa).mpr; change E y.val<a^(n+1) at hi
    change E y.val<a*a^n
    simpa only [zpow_add_one₀ (show a≠0 from (zero_lt_one.trans big.1).ne'),
      mul_comm a (a^n)] using hi
  have e : E v.val=1 := by
    by_contra! bad; have l' := lt_of_le_of_ne l bad.symm
    by_cases low : E v.val≤5/2
    · exact gap v l' low
    let w := U⁻¹/v
    have I : E v.inv=(E v.val)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [←map_mul,v.val_inv,map_one])
    have W : E w.val=a/E v.val := by change E (U.inv*v.inv)=_; rw [map_mul,I,div_eq_mul_inv]
    apply gap w
    · rw [W]; exact (one_lt_div (by linarith)).mpr r
    · rw [W,div_le_iff₀ (by linarith)]; nlinarith only [big.2,lt_of_not_ge low]
  have vv : v=1 := Units.ext (eInject (e.trans E.map_one.symm))
  use decide (E u.val<0),-n
  have eq : sign*sign=1 := by unfold sign; split <;> simp
  have sy : sign*y=u := by dsimp [y]; rw [←mul_assoc,eq,one_mul]
  have inv : U^(-n)=y := by rw [zpow_neg]; exact (inv_eq_of_mul_eq_one_right vv)
  rw [inv]; exact (show (if decide (E u.val<0) then (-1:Oˣ) else 1)=sign by simp [sign]) ▸ sy.symm

private lemma addE (a b c d e f : ℤ) : elem a b c+elem d e f=elem (a+d) (b+e) (c+f) := by
  unfold elem; push_cast; ring
private lemma scaleE (r a b c : ℤ) : (r:O)*elem a b c=elem (r*a) (r*b) (r*c) := by
  unfold elem; push_cast; ring
private lemma scalarE (n : ℤ) : (n:O)=elem n 0 0 := by simp [elem]
private noncomputable def orders (k : ℕ) : Subring O where
  carrier := {x | ∃ a : ℤ,∃ y : O,x=a+(2:O)^k*y}
  one_mem' := ⟨1,0,by simp⟩
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by rintro x y ⟨a,r,rfl⟩ ⟨b,s,rfl⟩; exact ⟨a+b,r+s,by push_cast; ring⟩
  neg_mem' := by rintro x ⟨a,r,rfl⟩; exact ⟨-a,-r,by push_cast; ring⟩
  mul_mem' := by rintro x y ⟨a,r,rfl⟩ ⟨b,s,rfl⟩; exact ⟨a*b,r*b+a*s+(2:O)^k*r*s,by push_cast; ring⟩
private lemma coordTest (k : ℕ) (a b c : ℤ) : elem a b c ∈ orders k ↔ (2:ℤ)^k∣b ∧ (2:ℤ)^k∣c := by
  constructor
  · rintro ⟨v,x,h⟩; obtain ⟨d,e,f,rfl⟩ := sur x
    rw [scalarE v,←show (((2:ℤ)^k:ℤ):O)=(2:O)^k by push_cast; rfl,scaleE,addE] at h
    obtain ⟨_,B,C⟩ := inj h; exact ⟨⟨e,by simpa using B⟩,⟨f,by simpa using C⟩⟩
  · rintro ⟨⟨e,rfl⟩,⟨f,rfl⟩⟩; exact ⟨a,elem 0 e f,by unfold elem; push_cast; ring⟩
private def powers : ℕ → ℤ × ℤ × ℤ
  | 0 => (1,0,0)
  | n+1 => let (a,b,c) := powers n; (c,a-5*c,b)
private lemma powersU (n : ℕ) : U.val^n=elem (powers n).1 (powers n).2.1 (powers n).2.2 := by
  induction n with
  | zero => simp [powers,elem]
  | succ n ih =>
    have u : U.val=elem 0 1 0 := by simp [U,elem]
    rw [pow_succ,ih,u,mulE]; rcases h : powers n with ⟨a,b,c⟩; simp [powers,h]
private lemma sig (n : ℕ) : (∃ a b c : ℤ,U.val^(7*2^n)=1+(2:O)^(n+1)*elem a b c ∧
    (¬(2:ℤ)∣b ∨ ¬(2:ℤ)∣c)) := by
  have a₀ : U.val^7=elem 25 (-124) (-10) := powersU 7
  have a₁ : U.val^14=elem 3105 (-18500) 14376 := powersU 14
  have start : ∃ a b c : ℤ,U.val^14=1+(2:O)^2*elem a b c ∧ (¬(2:ℤ)∣b ∨ ¬(2:ℤ)∣c) :=
    ⟨776,-4625,3594,by rw [a₁]; unfold elem; push_cast; ring,Or.inl (by decide)⟩
  cases n with
  | zero =>
    refine ⟨12,-62,-5,?_,Or.inr (by decide)⟩
    change U.val^7=1+2^1*elem 12 (-62) (-5); rw [a₀]; unfold elem; push_cast; ring
  | succ n =>
    induction n with
    | zero => exact start
    | succ n ih =>
      obtain ⟨a,b,c,h,odd⟩ := ih; let v := elem a b c; obtain ⟨x,y,z,e⟩ := sur (v^2)
      let m : ℤ := 2^(n+1)
      have ev : v+(m:O)*v^2=elem (a+m*x) (b+m*y) (c+m*z) := by rw [←e,scaleE,addE]
      refine ⟨a+m*x,b+m*y,c+m*z,?_,?_⟩
      · rw [←ev,show 7*2^(n+2)=(7*2^(n+1))*2 by ring,pow_mul,h]; change _=1+2^(n+2+1)*(v+(m:O)*v^2)
        change (1+2^(n+1+1)*v)^2=1+2^(n+2+1)*(v+(m:O)*v^2)
        dsimp [m]; push_cast; ring
      · have ev (a t : ℤ) (h : ¬(2:ℤ)∣a) : ¬(2:ℤ)∣a+m*t := by
          intro H
          exact h ((dvd_add_left
            (dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero n)) t)).mp H)
        exact odd.imp (fun H => ev _ _ H) (fun H => ev _ _ H)
private noncomputable def subgroup (k : ℕ) : Subgroup Oˣ where
  carrier := {u | u.val∈orders k ∧ u.inv∈orders k}
  one_mem' := ⟨(orders k).one_mem,(orders k).one_mem⟩
  mul_mem' := fun h g => ⟨(orders k).mul_mem h.1 g.1,(orders k).mul_mem g.2 h.2⟩
  inv_mem' := fun h => ⟨h.2,h.1⟩
private lemma inverseMem (u : Oˣ) (k : ℕ) (h : u.val ∈ orders k) : u.inv∈orders k := by
  obtain ⟨a,b,c,e⟩ := sur u.val
  have deg := degreeEq u.val.val a b c ((congrArg Subtype.val e).symm.trans (liftE ..))
  have rel : u.val^3-(sn a b c:ℤ)*u.val^2+(qn a b c:ℤ)*u.val=(nn a b c:ℤ) := by
    apply Subtype.ext; exact sub_eq_zero.mp deg
  let v := u.val^2-(sn a b c:ℤ)*u.val+(qn a b c:ℤ)
  have id : u.val*v=(nn a b c:ℤ) := by dsimp [v]; linear_combination rel
  have vm : v∈orders k := (orders k).add_mem ((orders k).sub_mem ((orders k).pow_mem h 2)
    ((orders k).mul_mem (intCast_mem _ _) h)) (intCast_mem _ _)
  have eq : u.inv=(nn a b c:ℤ)*v := by
    apply u.isUnit.mul_right_inj.mp; rw [u.val_inv,←mul_assoc,mul_comm u.val, mul_assoc,id]
    rcases normU u e with r|r <;> rw [r] <;> norm_num
  rw [eq]; exact (orders k).mul_mem (intCast_mem _ _) vm
private lemma belongs (u : Oˣ) (k : ℕ) : u∈subgroup k ↔ u.val∈orders k :=
  ⟨And.left,fun h => ⟨h,inverseMem _ _ h⟩⟩
private lemma down (k : ℕ) : orders (k+1)≤orders k := by
  rintro x ⟨a,y,h⟩; exact ⟨a,2*y,by rw [h,pow_succ (2:O) k]; ring⟩
private lemma downOne {k : ℕ} (hk : 0 < k) : orders k≤orders 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; induction n with
  | zero => rfl
  | succ n ih => exact (down _).trans (ih (Nat.succ_pos _))
private lemma step (n : ℕ) : U^(7*2^n)∈subgroup (n+1) ∧ U^(7*2^n)∉subgroup (n+2) := by
  obtain ⟨a,b,c,e,d⟩ := sig n
  rw [belongs,belongs,Units.val_pow_eq_pow_val,e]; refine ⟨⟨1,elem a b c,by simp⟩,?_⟩
  intro m; have H : elem (1+2^(n+1)*a) (2^(n+1)*b) (2^(n+1)*c)∈orders (n+2) := by
    have eq : elem (1+2^(n+1)*a) (2^(n+1)*b) (2^(n+1)*c)=1+(2:O)^(n+1)*elem a b c := by
      unfold elem; push_cast; ring
    exact eq ▸ m
  obtain ⟨B,C⟩ := (coordTest ..).mp H
  have cancel (x : ℤ) (h : (2:ℤ)^(n+2) ∣ 2^(n+1)*x) : (2:ℤ)∣x :=
    (mul_dvd_mul_iff_left (pow_ne_zero (n+1) (by decide : (2:ℤ)≠0))).mp
      (by simpa only [pow_succ (2:ℤ) (n+1)] using h)
  exact d.elim (fun h => h (cancel _ B)) (fun h => h (cancel _ C))
private lemma mkOne (H : Subgroup Oˣ) (u : Oˣ) : QuotientGroup.mk' H u=1 ↔ u∈H :=
  QuotientGroup.eq_one_iff _
local instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
private lemma oddOrder : orderOf (QuotientGroup.mk' (subgroup 1) U)=7 := by
  apply orderOf_eq_prime
  · rw [←map_pow,mkOne]; exact (step 0).1
  · intro h; have hh := (belongs U 1).mp ((mkOne _ _).mp h); change tO∈orders 1 at hh
    rw [show tO=elem 0 1 0 by simp [elem],coordTest] at hh; exact (by decide : ¬(2:ℤ)^1∣1) hh.1
private lemma order (k : ℕ) : orderOf (QuotientGroup.mk' (subgroup (k+1)) U)=7*2^k := by
  let H := subgroup (k+1); let q : Oˣ →* Oˣ ⧸ (subgroup (k+1)) := QuotientGroup.mk' (subgroup (k+1))
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [←map_pow,mkOne]; exact (step k).1
  · intro p hp h; rcases hp.dvd_mul.mp h with h|h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h
      rw [Nat.mul_div_cancel_left _ (by decide : 0<7),←map_pow]; intro HH
      have H := (mkOne _ _).mp HH; have small := downOne (Nat.succ_pos k) ((belongs _ _).mp H)
      have e : (QuotientGroup.mk' (subgroup 1) U)^(2^k)=1 := by
        rw [←map_pow,mkOne,belongs]; exact small
      have dv := orderOf_dvd_of_pow_eq_one e; rw [oddOrder] at dv
      exact (by decide : ¬7∣2) ((by decide : Nat.Prime 7).dvd_of_dvd_pow dv)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      cases k with
      | zero => simp at h
      | succ n =>
        rw [show 7*2^(n+1)/2=7*2^n by
          rw [pow_succ,←mul_assoc,Nat.mul_div_cancel _ (by decide)],←map_pow]
        exact fun h => (step n).2 ((mkOne _ _).mp h)

private lemma unique (s t : Bool) (n m : ℤ)
    (h : (if s then (-1 : Oˣ) else 1) * U ^ n = (if t then -1 else 1) * U ^ m) : s=t ∧ n=m := by
  have u : 0<E U.val := by
    have p : E U.val*E U.inv=1 := by rw [←map_mul,U.val_inv,map_one]
    by_contra! z; linarith [mul_nonpos_of_nonpos_of_nonneg z (zero_lt_one.trans big.1).le]
  have small : E U.val<1 := by
    have h : E U.val*E U.inv=1 := by rw [←map_mul,U.val_inv,map_one]
    by_contra! n; nlinarith [mul_nonneg (sub_nonneg.mpr n) (zero_lt_one.trans big.1).le,big.1]
  have e := congrArg (fun v : Oˣ => E v.val) h
  cases s <;> cases t <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,Units.val_neg,map_neg,
      neg_one_mul,evalUnit] at e
  all_goals
    first
    | exact ⟨rfl,(zpow_right_strictAnti₀ u small).injective e⟩
    | exact ⟨rfl,(zpow_right_strictAnti₀ u small).injective (neg_injective e)⟩
    | linarith [zpow_pos u n,zpow_pos u m]
private lemma disc : NumberField.discr K= -527 := by
  let f (i : Fin 3) := tO^i.val
  have sp : Submodule.span ℤ (Set.range f)=⊤ := by
    apply top_unique; intro x _; obtain ⟨a,b,c,rfl⟩ := sur x
    have h (j : Fin 3) : f j ∈ Submodule.span ℤ (Set.range f) := Submodule.subset_span ⟨_,rfl⟩
    let M := Submodule.span ℤ (Set.range f)
    have e : elem a b c=a • f 0+b • f 1+c • f 2 := by simp [elem,f,zsmul_eq_mul]
    rw [e]
    exact M.add_mem (M.add_mem (M.smul_mem _ (h 0)) (M.smul_mem _ (h 1))) (M.smul_mem _ (h 2))
  let basis := basisOfTopLeSpanOfCardEqFinrank (R:=ℤ) f sp.ge
    (by rw [Fintype.card_fin,RingOfIntegers.rank,rank])
  exact (NumberField.discr_eq_discr K basis).symm.trans (by simpa [basis] using gram)
private lemma idxG (k : ℕ) : (subgroup (k+1)).index=7*2^k := by
  let H := subgroup (k+1); let q : Oˣ →* Oˣ ⧸ (subgroup (k+1)) := QuotientGroup.mk' (subgroup (k+1))
  have neg : q (-1)=1 := (mkOne _ _).mpr ((belongs _ _).mpr ((orders _).neg_mem (orders _).one_mem))
  have gen : Subgroup.zpowers (q U)=⊤ := by
    apply top_unique; intro y _; obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective H y
    obtain ⟨s,n,e⟩ := rep u; rw [e]; change q ((if s then -1 else 1)*U^n) ∈ _
    rw [map_mul,map_zpow]; cases s <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,map_one,neg] <;>
      exact ((one_mul ((q U)^n)).symm ▸
        (Subgroup.zpowers (q U)).zpow_mem (Subgroup.mem_zpowers _) n)
  exact (orderOf_eq_card_of_zpowers_eq_top gen).symm.trans (order k)
private lemma signed (k : ℕ) (u : Oˣ) : u∈subgroup (k+1) ↔
    ∃ s : Bool,∃ n : ℤ,u=(if s then -1 else 1)*(U^(7*2^k))^n := by
  let H := subgroup (k+1); let q : Oˣ →* Oˣ ⧸ (subgroup (k+1)) := QuotientGroup.mk' (subgroup (k+1))
  have signs (s : Bool) : (if s then (-1:Oˣ) else 1)∈H := by
    cases s
    · exact H.one_mem
    · exact (belongs _ _).mpr ((orders _).neg_mem (orders _).one_mem)
  constructor
  · intro h; obtain ⟨s,n,rfl⟩ := rep u
    have m := (H.mul_mem_cancel_left (signs s)).mp h
    have z : q U^n=1 := (map_zpow q U n).symm.trans ((mkOne (subgroup (k+1)) (U^n)).mpr m)
    have d := orderOf_dvd_iff_zpow_eq_one.mpr z
    change ((orderOf (QuotientGroup.mk' (subgroup (k+1)) U):ℕ):ℤ)∣n at d
    rw [order] at d; obtain ⟨a,ha⟩ := d; use s,a; rw [ha,zpow_mul,zpow_natCast]
  · rintro ⟨s,n,rfl⟩; exact H.mul_mem (signs _) (H.zpow_mem (step k).1 _)

end CubicDyadicUnits
open NumberField Module CubicDyadicUnits
attribute [local instance] CubicDyadicUnits.cubicIrred CubicDyadicUnits.cubicField

/-- **A fundamental cubic unit and its dyadic order indices at discriminant minus 527.**
Let α be a root of X³+5X−1. The full ring of integers is ℤ[α], of discriminant −527, and its
units are uniquely ±αⁿ. For k≥1 the order ℤ+2ᵏO inside the full ring O has unit group generated
by −1 and α raised to 7·2ᵏ⁻¹, where the exponent means seven times two to the power k−1.
Its index in the full unit group is 7·2ᵏ⁻¹. The seventh and fourteenth powers have coordinates
(25,−124,−10) and (3105,−18500,14376) in the power basis. Squaring these gives the exact
successive congruence obstructions.

Source: P. Stevenhagen, *Number Rings*, [Exercises 21–22, p. 64](https://websites.math.leidenuniv.nl/algebra/ant.pdf#page=64).
The fundamental unit is the specialization at five; the dyadic unit indices are deduced here. -/
public theorem
    a_fundamental_cubic_unit_and_its_dyadic_order_indices_at_discriminant_minus_527 :
    let O := 𝓞 K
    ∃ u : Oˣ,u.val.val=AdjoinRoot.root (Polynomial.X^3+5*Polynomial.X-1 : Polynomial ℚ) ∧
    Algebra.adjoin ℤ ({u.val}:Set O)=⊤ ∧ NumberField.discr K= -527 ∧
    (∀ v : Oˣ,∃! e : Bool × ℤ,v=(if e.1 then -1 else 1)*u^e.2) ∧
    u.val^7=25-124*u.val-10*u.val^2 ∧ u.val^14=3105-18500*u.val+14376*u.val^2 ∧
    ∀ k : ℕ,let m := 7*2^k
      ∃ R : Subring O,(∀ x,x∈R ↔ ∃ a : ℤ,∃ y : O,x=a+(2:O)^(k+1)*y) ∧
        ∃ H : Subgroup Oˣ,(∀ x,x∈H ↔ x.val∈R ∧ x.inv∈R) ∧ H.index=m ∧
          ∀ x,x∈H ↔ ∃ s : Bool,∃ n : ℤ,x=(if s then -1 else 1)*(u^m)^n := by
  refine ⟨U,rfl,span,disc,?_,?_,?_,fun k =>
     ⟨orders (k+1),fun _ => Iff.rfl,subgroup (k+1),fun _ => Iff.rfl,idxG k,signed k⟩⟩
  · intro v; obtain ⟨s,n,h⟩ := rep v; refine ⟨(s,n),h,?_⟩; rintro ⟨j,k⟩ e
    obtain ⟨a,b⟩ := unique _ _ _ _ (e.symm.trans h); exact Prod.ext a b
  · rw [powersU]; change elem 25 (-124) (-10)=_; unfold elem
    change _=25-124*tO-10*tO^2; push_cast; ring
  · rw [powersU]; change elem 3105 (-18500) 14376=_; unfold elem
    change _=3105-18500*tO+14376*tO^2; push_cast; ring

end MetaMathlibExt
