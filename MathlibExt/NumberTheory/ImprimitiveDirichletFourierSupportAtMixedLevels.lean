/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic

/-! # Fourier coefficients of Dirichlet characters induced to mixed prime levels -/

namespace MetaMathlibExt
open Finset ArithmeticFunction DirichletCharacter Complex
private noncomputable abbrev e (n t : ℕ) := exp (2*(Real.pi:ℂ)*I*t/n)
private lemma eStd (n a : ℕ) [NeZero n] : e n a=ZMod.stdAddChar (a:ZMod n) := by
  simpa [e] using (ZMod.stdAddChar_coe (N:=n) (a:ℤ)).symm
private lemma scale (n a b : ℕ) (B : b ≠ 0) : e (n*b) (a*b)=e n a := by
  dsimp only [e]; push_cast; congr 1; field_simp
private lemma rangeSum (n : ℕ) [NeZero n] (u : ZMod n → ℂ) :
    ∑ x : ZMod n,u x=∑ a∈range n,u a := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ u i) n]; symm
  apply Fintype.sum_equiv (ZMod.finEquiv n).toEquiv; intro i; congr 1
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact ZMod.natCast_zmod_val (show ZMod (n+1) from i)
private lemma gauss (n k : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) :
    gaussSum χ (ZMod.stdAddChar.mulShift (k:ZMod n))=∑ a∈range n, χ a*e n (k*a) := by
  rw [gaussSum,rangeSum]; apply sum_congr rfl; intro a _; rw [eStd,Nat.cast_mul]; rfl
private lemma blocks (f l : ℕ) (g : ℕ → ℂ) :
    ∑ a∈range (f*l),g a=∑ j∈range l,∑ a∈range f,g (a+f*j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [add_comm]
private lemma orth (l k : ℕ) [NeZero l] : (∑ j∈range l,e l (k*j))=if l∣k then (l:ℂ) else 0 := by
  let ψ : AddChar (ZMod l) ℂ := ZMod.stdAddChar.mulShift (k:ZMod l)
  have S : (∑ j∈range l,e l (k*j))=∑ a : ZMod l,ψ a := by
    rw [rangeSum]; apply sum_congr rfl; intro a _; rw [eStd,Nat.cast_mul]; rfl
  have T : ψ=1 ↔ l∣k := by
    constructor
    · intro h; have E := congrArg (fun a : AddChar (ZMod l) ℂ ↦ a 1) h
      change ZMod.stdAddChar ((k:ZMod l)*1)=1 at E; rw [mul_one] at E
      exact (ZMod.natCast_eq_zero_iff ..).mp (ZMod.injective_stdAddChar (E.trans
          ZMod.stdAddChar.map_zero_eq_one.symm))
    · intro h
      have E := (ZMod.natCast_eq_zero_iff k l).mpr h
      dsimp only [ψ]
      rw [E,AddChar.mulShift_zero]
  rw [S]; by_cases D : l∣k
  · rw [T.mpr D,ite_eq_left D]; simp
  · rw [AddChar.sum_eq_zero_of_ne_one (fun h ↦ D (T.mp h)),ite_eq_right D]
private lemma periodSum {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) (l k : ℕ) (L : l ≠ 0) :
    (∑ a∈range (f*l), χ a*e (f*l) (k*a))=
      if l∣k then l*gaussSum χ (ZMod.stdAddChar.mulShift ((k/l:ℕ):ZMod f)) else 0 := by
  let _ : NeZero l := ⟨L⟩
  have term (a j : ℕ) : χ (a+f*j:ℕ)*e (f*l) (k*(a+f*j))=(χ a*e (f*l) (k*a))*e l (k*j) := by
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,mul_assoc]; congr 1
    dsimp only [e]
    rw [← Complex.exp_add]
    push_cast
    congr 1
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne f)]
  rw [blocks]; simp_rw [term,← sum_mul]; rw [← mul_sum,orth]; split_ifs with D
  · obtain ⟨t,rfl⟩ := D; rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero L),gauss,mul_comm]
    congr 1; apply sum_congr rfl; intro i _; rw [show l*t*i=t*i*l by ring,scale _ _ _ L]
  · rw [mul_zero]
private lemma muTest (l a : ℕ) (L : l ≠ 0) :
    (∑ d∈l.divisors, if d∣a then (moebius d:ℂ) else 0)=if a.Coprime l then 1 else 0 := by
  have nz := (Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero L)).ne'
  have E : l.divisors.filter (·∣a)=(a.gcd l).divisors := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,L,nz,and_comm]
  rw [← sum_filter,E]
  have S := congrArg (fun g : ArithmeticFunction ℂ ↦ g (a.gcd l)) (coe_moebius_mul_coe_zeta (R:=ℂ))
  simpa only [coe_mul_zeta_apply,ArithmeticFunction.intCoe_apply,ArithmeticFunction.one_apply,
      Nat.Coprime] using S
private lemma induced {f l : ℕ} [NeZero f] [NeZero l] (χ : DirichletCharacter ℂ f) (a : ℕ) :
    changeLevel (dvd_mul_right f l) χ a=χ a*(∑ d∈l.divisors,if d∣a then (moebius d:ℂ) else 0) := by
  rw [muTest _ _ (NeZero.ne l)]; by_cases F : a.Coprime f <;> by_cases L : a.Coprime l
  · rw [ite_eq_left L,mul_one]; let u := ZMod.unitOfCoprime a (Nat.coprime_mul_iff_right.mpr ⟨F,L⟩)
    have T := changeLevel_eq_cast_of_dvd χ (dvd_mul_right f l) u
    simpa only [u,ZMod.coe_unitOfCoprime,ZMod.cast_natCast (dvd_mul_right f l)] using T
  all_goals have N : ¬a.Coprime (f*l) := by rw [Nat.coprime_mul_iff_right]; tauto
  all_goals rw [MulChar.map_nonunit _ (fun h ↦ N ((ZMod.isUnit_iff_coprime ..).mp h))]
  all_goals first
    | rw [ite_eq_right L,mul_zero]
    | rw [MulChar.map_nonunit _ (fun h ↦ F ((ZMod.isUnit_iff_coprime ..).mp h)),zero_mul]
private lemma sumMultiples (d n : ℕ) (D : 0 < d) (u : ℕ → ℂ) :
    (∑ a∈range (n*d) with d∣a,u a)=∑ b∈range n,u (b*d) := by
  symm; apply sum_bij' (fun b _ ↦ b*d) (fun a _ ↦ a/d)
  · intro b h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_right (mem_range.mp h) D),
        dvd_mul_left ..⟩
  · intro a h
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul D).mpr (mem_range.mp (mem_filter.mp h).1))
  · intro b _; exact Nat.mul_div_cancel _ D
  · intro a h; exact Nat.div_mul_cancel (mem_filter.mp h).2
  · intros; rfl
private lemma formula {f l : ℕ} [NeZero f] [NeZero l] (χ : DirichletCharacter ℂ f)
    (H : χ.IsPrimitive) (k : ℕ) :
    gaussSum (changeLevel (dvd_mul_right f l) χ) (ZMod.stdAddChar.mulShift (k:ZMod (f*l)))=
      gaussSum χ ZMod.stdAddChar*(∑ d∈l.divisors,
          if l/d∣k then (moebius d:ℂ)*χ d*(l/d:ℕ)*χ⁻¹ (k/(l/d):ℕ) else 0) := by
  rw [gauss]; simp_rw [induced,mul_sum,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro d hd
  have D := Nat.pos_of_mem_divisors hd; have dv := Nat.dvd_of_mem_divisors hd
  have q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos l) dv) D
  have eq : f*l=(f*(l/d))*d := by rw [mul_assoc,Nat.div_mul_cancel dv]
  let u (a : ℕ) := χ a*(moebius d:ℂ)*e (f*l) (k*a)
  have S : (∑ x∈range (f*l),χ x*(if d∣x then (moebius d:ℂ) else 0)*e (f*l) (k*x))=
      ∑ x∈range (f*(l/d)),u (x*d) := by
    rw [← sumMultiples _ _ D,sum_filter,← eq]
    apply sum_congr rfl
    intro x _
    split_ifs <;> simp [u]
  rw [S]; have T (x : ℕ) : u (x*d)=((moebius d:ℂ)*χ d)*(χ x*e (f*(l/d)) (k*x)) := by
    dsimp only [u]; rw [Nat.cast_mul,map_mul,eq,← mul_assoc k x d,scale _ _ _ D.ne']; ring
  simp_rw [T,← mul_sum]; rw [periodSum _ _ _ q.ne']; split_ifs
  · rw [gaussSum_mulShift_of_isPrimitive _ H]; ring
  · ring

private lemma ordinary {f l : ℕ} [NeZero f] [NeZero l] (χ : DirichletCharacter ℂ f)
    (H : χ.IsPrimitive) :
    gaussSum (changeLevel (dvd_mul_right f l) χ) ZMod.stdAddChar=
      (moebius l:ℂ)*χ l*gaussSum χ ZMod.stdAddChar := by
  have S := formula (l:=l) χ H 1; rw [Nat.cast_one,AddChar.mulShift_one] at S
  rw [S,sum_eq_single l];
  · simp [Nat.div_self (NeZero.pos l),mul_comm]
  · intro b hb ne; have dv := Nat.dvd_of_mem_divisors hb; have T : ¬l/b∣1 := by
      intro t
      have e := Nat.eq_one_of_dvd_one t
      have w := Nat.div_mul_cancel dv
      rw [e,one_mul] at w
      exact ne w
    rw [ite_eq_right T]
  · intro h; exact (h (Nat.mem_divisors_self _ (NeZero.ne l))).elim
private lemma ordinaryAt {f m : ℕ} [NeZero f] [NeZero m] (χ : DirichletCharacter ℂ f)
    (H : χ.IsPrimitive) (D : f ∣ m) : gaussSum (changeLevel D χ) ZMod.stdAddChar=
      (moebius (m/f):ℂ)*χ (m/f:ℕ)*gaussSum χ ZMod.stdAddChar := by
  obtain ⟨l,rfl⟩ := D; let _ : NeZero l := ⟨right_ne_zero_of_mul (NeZero.ne (f*l))⟩
  rw [Nat.mul_div_cancel_left _ (NeZero.pos f)]; exact ordinary χ H
private lemma unitsG {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (k : ℕ) :
    gaussSum χ (ZMod.stdAddChar.mulShift (k:ZMod n))=∑ u : (ZMod n)ˣ,χ u*e n (k*u.val.val) := by
  classical
  let g (a : ZMod n) := χ a*ZMod.stdAddChar ((k:ZMod n)*a)
  change ∑ a : ZMod n,g a=_
  rw [← sum_filter_of_ne (p:=IsUnit) (fun a _ h ↦ MulChar.apply_ne_zero_iff.mp
      (left_ne_zero_of_mul h))]
  refine sum_bij' (fun a h ↦ (mem_filter.mp h).2.unit) (fun (u : (ZMod n)ˣ) _ ↦ u.val) ?_ ?_ ?_ ?_
      ?_
  · intros; exact mem_univ _
  · intro u _; exact mem_filter.mpr ⟨mem_univ _,u.isUnit⟩
  · intro a h; exact (mem_filter.mp h).2.unit_spec
  · intro u _; exact Units.ext u.isUnit.unit_spec
  · intro a h; rw [eStd,Nat.cast_mul,ZMod.natCast_zmod_val,(mem_filter.mp h).2.unit_spec]
private lemma fiber {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (p : G →* H) (P : Function.Surjective p) (g : H → ℂ) :
    ∑ a,g (p a)=(Nat.card p.ker:ℂ)*∑ b,g b := by
  classical
  rw [← Fintype.sum_fiberwise (fun a ↦ p a)]; rw [mul_sum]; apply sum_congr rfl; intro b _
  simp_rw [show ∀ x : {a // p a=b},p x.val=b from fun x ↦ x.prop]
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  congr 2; exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective P b)
private lemma normDown {n m : ℕ} [NeZero n] [NeZero m] (χ : DirichletCharacter ℂ m)
    (M : m ∣ n) (c r : ℕ) (N : n = m * c) (R : r.Coprime m) :
    ‖gaussSum (changeLevel M χ) (ZMod.stdAddChar.mulShift ((r*c:ℕ):ZMod n))‖=
      (n.totient/m.totient:ℕ)*‖gaussSum χ ZMod.stdAddChar‖ := by
  let p := ZMod.unitsMap M; have sur := ZMod.unitsMap_surjective M
  have C : c≠0 := fun e ↦ NeZero.ne n (N.trans (by rw [e,mul_zero]))
  have val (u : (ZMod n)ˣ) : (p u).val=(u.val.val:ZMod m) := by
    change ZMod.castHom M (ZMod m) u.val=_; conv_lhs => rw [← ZMod.natCast_zmod_val u.val,
        map_natCast]
  have coeff (u : (ZMod n)ˣ) : changeLevel M χ u=χ (p u) := changeLevel_eq_cast_of_dvd χ M u
  have freq (u : (ZMod n)ˣ) : e n (r*c*u.val.val)=e m (r*(p u).val.val) := by
    rw [congrArg (fun a ↦ e a (r*c*u.val.val)) N,show r*c*u.val.val=r*u.val.val*c by ring,
        scale _ _ _ C,eStd,eStd,Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val,val]
  have g := unitsG (changeLevel M χ) (r*c); simp_rw [coeff,freq] at g
  rw [g,fiber p sur (fun u ↦ χ u*e m (r*u.val.val)),← unitsG,norm_mul]
  have card := Subgroup.card_ker_mul_card_of_surjective sur
  rw [Nat.card_eq_fintype_card (α:=(ZMod m)ˣ),Nat.card_eq_fintype_card (α:=(ZMod n)ˣ),
      ZMod.card_units_eq_totient,ZMod.card_units_eq_totient] at card
  have cnt : n.totient/m.totient=Nat.card p.ker := by
    rw [← card,Nat.mul_div_cancel _ (Nat.totient_pos.mpr (NeZero.pos m))]
  rw [cnt,Complex.norm_natCast]; congr 1
  let u := ZMod.unitOfCoprime r R; change ‖gaussSum χ (ZMod.stdAddChar.mulShift (u:ZMod m))‖=_
  rw [gaussSum_mulShift_eq,norm_mul]
  have U : ‖χ⁻¹ u‖=1 := norm_eq_one_of_mem_rootsOfUnity (MulChar.apply_mem_rootsOfUnity (χ:=χ⁻¹) u)
  rw [U,one_mul]
private noncomputable def amp (f n k : ℕ) : ℕ :=
  let m := n/(k.gcd n)
  if f∣m ∧ Squarefree (m/f) ∧ (m/f).Coprime f then n.totient/m.totient else 0
private lemma spectrum {f n : ℕ} [NeZero f] [NeZero n] (χ : DirichletCharacter ℂ f)
    (H : χ.IsPrimitive) (F : f ∣ n) (k : ℕ) :
    ‖gaussSum (changeLevel F χ) (ZMod.stdAddChar.mulShift (k:ZMod n))‖=
      amp f n k*Real.sqrt f := by
  let c := k.gcd n; let m := n/c; let r := k/c
  have C : 0<c := Nat.gcd_pos_of_pos_right _ (NeZero.pos n)
  have dv : c∣n := Nat.gcd_dvd_right ..; have D : m*c=n := Nat.div_mul_cancel dv
  have R : r*c=k := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have _ : NeZero m := ⟨left_ne_zero_of_mul (D ▸ NeZero.ne n)⟩
  have M : m∣n := ⟨c,D.symm⟩; have cop : r.Coprime m := Nat.coprime_div_gcd_div_gcd C
  let ψ := ZMod.stdAddChar.mulShift (k:ZMod n)
  by_cases Fm : f∣m
  · rw [changeLevel_trans χ Fm M,← R,normDown _ M c r D.symm cop,R]
    let j := m/f; have J : f*j=m := Nat.mul_div_cancel' Fm
    have o := ordinaryAt χ H Fm; rw [o,norm_mul,norm_mul,norm_gaussSum_stdAddChar H]
    change _=(((if f∣m ∧ Squarefree j ∧ j.Coprime f then n.totient/m.totient else 0):ℕ):ℝ)*_
    by_cases S : Squarefree j <;> by_cases V : j.Coprime f
    · have mu : ‖(moebius j:ℂ)‖=1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree S,Int.cast_pow,Int.cast_neg,
            Int.cast_one,norm_pow,norm_neg,norm_one,one_pow]
      have hχ : ‖χ j‖=1 :=
          norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity (ZMod.unitOfCoprime j V))
      rw [ite_eq_left ⟨Fm,S,V⟩,mu,hχ,one_mul,one_mul]
    all_goals
      rw [ite_eq_right (by tauto)]
      first
      | rw [moebius_eq_zero_of_not_squarefree S]; simp
      | rw [MulChar.map_nonunit _ (fun h ↦ V ((ZMod.isUnit_iff_coprime ..).mp h))]; simp
  · have kill : gaussSum (changeLevel F χ) ψ=0 := by
      by_contra N; have T : ψ.mulShift (m:ZMod n)=1 := by
        ext a; change ZMod.stdAddChar ((k:ZMod n)*((m:ZMod n)*a))=1
        rw [← mul_assoc,← Nat.cast_mul,show k*m=r*n from by rw [← R,← D]; ring,Nat.cast_mul,
            ZMod.natCast_self,mul_zero,zero_mul,AddChar.map_zero_eq_one]
      have E := factorsThrough_of_gaussSum_ne_zero ψ M T N
      rw [← mem_conductorSet_iff,mem_conductorSet_iff_conductor_dvd _ M,conductor_changeLevel,
          H] at E
      exact Fm E
    change ‖gaussSum _ ψ‖=_
    rw [kill,norm_zero]
    simp only [amp,show ¬f∣n/k.gcd n from Fm,false_and,ite_false,Nat.cast_zero,zero_mul]

private def evenRow (x : ZMod 8) : ℤ := ![0,1,0,-1,0,-1,0,1] x
private def modEight : MulChar (ZMod 8) ℤ where
  toFun := evenRow
  map_one' := rfl
  map_mul' := by decide +kernel
  map_nonunit' := by decide +kernel
private noncomputable abbrev eta : DirichletCharacter ℂ 8 :=
    modEight.ringHomComp (Int.castRingHom ℂ)
private lemma primitive : eta.IsPrimitive := by
  have H := conductor_dvd_level eta; by_contra T; change eta.conductor≠8 at T
  have h : eta.conductor∣4 := (by decide : ∀ i : Fin 9, i.val∣8 → i.val≠8 → i.val∣4) ⟨_,
      Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) H)⟩ H T
  have F := (mem_conductorSet_iff_conductor_dvd eta (by decide : 4∣8)).mpr h
  rw [mem_conductorSet_iff,factorsThrough_iff_ker_unitsMap (by decide : 4∣8)] at F
  let u := ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 8)
  have M := congrArg Units.val (F (by decide +kernel : u∈(ZMod.unitsMap (by decide : 4∣8)).ker))
  change ((-1:ℤ):ℂ)=1 at M; norm_num at M
private def rate (k : ℕ) : ℕ := if k%4=2 ∧
    k%3=0 then (if k%9=0 then 12 else 6)*(if k%5=0 then 4 else 1) else 0
private lemma rates : ∀ j : Fin 720, amp 8 720 j.val=rate j.val := by decide +kernel

/-- **Fourier support of an imprimitive Dirichlet character at mixed levels.**
For a primitive character of conductor $f$, the coefficient at level $N=fL$ is a divisor
sum times the primitive Gauss sum. Writing $m=N/\gcd(k,N)$, it is nonzero precisely when
$f\mid m$ and $m/f$ is squarefree and coprime to $f$. At level 720 the even primitive
quadratic character of conductor eight has exactly sixty nonzero frequencies. Equivalently, for
$p\mid f$ one needs $v_p(k)=v_p(L)$; for $p\mid L$ with $p\nmid f$ one needs
$v_p(k)\ge v_p(L)-1$, with $v_p(0)=\infty$. In the divisor sum, nonsquarefree terms
and terms sharing a prime with $f$ vanish.

Source: K. Conrad, [*Gauss and Jacobi sums on finite fields and Z/mZ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf),
Examples 3.4, 3.7, 3.11 and Remark 3.13, pp. 5–7. The mixed-level formulas, support
criterion and complete spectrum at 720 are derived here. -/
public theorem the_fourier_support_of_an_imprimitive_dirichlet_character_at_mixed_prime_levels :
    (∀ (f l : ℕ) [NeZero f] [NeZero l] (χ : DirichletCharacter ℂ f), χ.IsPrimitive → ∀ k : ℕ,
      let τ := gaussSum χ ZMod.stdAddChar
      let N := f*l; let m := N/(k.gcd N)
      let G := gaussSum (changeLevel (dvd_mul_right f l) χ) (ZMod.stdAddChar.mulShift (k:ZMod N))
      G=τ*(∑ d∈l.divisors, if l/d∣k then (moebius d:ℂ)*χ d*(l/d:ℕ)*χ⁻¹ (k/(l/d):ℕ) else 0) ∧
        (G≠0 ↔ f∣m ∧ Squarefree (m/f) ∧ (m/f).Coprime f)) ∧
    ∃ χ : DirichletCharacter ℂ 8, χ.IsPrimitive ∧ χ (-1)=1 ∧ χ 5= -1 ∧
      let G (k : Fin 720) := gaussSum (changeLevel (by decide : 8∣720) χ)
        (ZMod.stdAddChar.mulShift (k.val:ZMod 720))
      ∃ w : Fin 720 → ℕ, (∀ k, ‖G k‖=w k*Real.sqrt 8) ∧
        ((univ:Finset (Fin 720)).filter (fun k ↦ w k≠0)).card=60 ∧
        (∀ i : Fin 4, ((univ:Finset (Fin 720)).filter (fun k ↦ w k=![6,12,24,48] i)).card=![32,16,
            8,4] i) := by
  constructor
  · intro f l _ _ χ H k; refine ⟨formula χ H k,?_⟩
    let n := f*l; let m := n/(k.gcd n)
    let _ : NeZero n := ⟨mul_ne_zero (NeZero.ne f) (NeZero.ne l)⟩
    have D := Nat.gcd_dvd_right k n; have C := Nat.gcd_pos_of_pos_right k (NeZero.pos n)
    have mpos : 0<m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) D) C
    have M : m∣n := ⟨_,(Nat.div_mul_cancel D).symm⟩
    have tot : 0<n.totient/m.totient := Nat.div_pos (Nat.le_of_dvd (Nat.totient_pos.mpr
        (NeZero.pos n)) (Nat.totient_dvd_of_dvd M)) (Nat.totient_pos.mpr mpos)
    rw [← norm_ne_zero_iff,spectrum _ H _ k]; change (amp f n k:ℝ)*Real.sqrt f≠0 ↔ _
    dsimp only [amp]; split_ifs with T
    · exact iff_of_true (mul_ne_zero (Nat.cast_ne_zero.mpr tot.ne') (Real.sqrt_pos.mpr
        (by exact_mod_cast NeZero.pos f)).ne') T
    · exact iff_of_false (by simp) T
  · refine ⟨eta,primitive,?_,?_,(fun k ↦ rate k.val),?_,?_,?_⟩
    · change ((evenRow (-1):ℤ):ℂ)=1; exact_mod_cast (by decide : evenRow (-1)=1)
    · change ((evenRow 5:ℤ):ℂ)= -1; exact_mod_cast (by decide : evenRow 5= -1)
    · intro k; rw [spectrum _ primitive _ k.val,rates]; norm_num
    · decide +kernel
    · decide +kernel

end MetaMathlibExt
