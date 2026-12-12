/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import MathlibExt.NumberTheory.QuadraticForms.AlignedForms
public import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MinusFortyOne

open NumberField UniqueFactorizationMonoid
open scoped nonZeroDivisors
private abbrev K := QuadraticAlgebra ℚ (-41) 0
@[expose] public local instance noRoot : Fact (∀ x : ℚ,x^2≠ -41+0*x) :=
  ⟨fun x h => by nlinarith [sq_nonneg x]⟩
@[expose] public local instance nf : NumberField (QuadraticAlgebra ℚ (-41) 0) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance
private abbrev O := 𝓞 K
private def w : K := ⟨0,1⟩
private lemma sqW : w^2=((-41:ℤ):K) := by decide +kernel
private lemma sf : Squarefree (-41:ℤ) := by rw [←Int.squarefree_natAbs]; decide +kernel
private lemma disc : discr K= -164 := by
  exact (discr_eq_of_sq_eq (QuadraticAlgebra.finrank_eq_two ..) sqW sf (by decide)).trans
    (by decide)
private lemma ints (z : K) : z ∈ integralClosure ℤ K ↔ ∃ a b : ℤ,z=⟨a,b⟩ := by
  rw [mem_integralClosure_iff_of_sq_eq (QuadraticAlgebra.finrank_eq_two ..) sqW sf (by decide)]
  simp only [show (-41:ℤ)%4≠1 by decide,ite_false]
  apply exists_congr; intro a; apply exists_congr; intro b
  have e : (a:K)+b*w=(⟨a,b⟩:K) := by ext <;> simp [w]
  rw [e]
private def root : O := ⟨w,(ints w).mpr ⟨0,1,rfl⟩⟩
private lemma rootSq : root^2= -41 := by apply Subtype.ext; exact sqW
private abbrev T := QuadraticAlgebra ℤ (-41) 0
private def point (z : T) : O := ⟨⟨z.re,z.im⟩,(ints _).mpr ⟨_,_,rfl⟩⟩
private def emb : T →+* O where
  toFun := point
  map_one' := by apply Subtype.ext; rfl
  map_zero' := by apply Subtype.ext; rfl
  map_add' x y := by
    apply Subtype.ext; change (⟨(x+y).re,(x+y).im⟩:K)=⟨x.re,x.im⟩+⟨y.re,y.im⟩
    apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by
    apply Subtype.ext; change (⟨(x*y).re,(x*y).im⟩:K)=⟨x.re,x.im⟩*⟨y.re,y.im⟩
    apply QuadraticAlgebra.ext <;> simp
private noncomputable def model : T ≃+* O := RingEquiv.ofBijective emb ⟨by
  intro x y h; apply QuadraticAlgebra.ext
  · exact Int.cast_injective (α:=ℚ) (congrArg (fun z : O => z.val.re) h)
  · exact Int.cast_injective (α:=ℚ) (congrArg (fun z : O => z.val.im) h),by
  intro z; obtain ⟨a,b,e⟩ := (ints (z:K)).mp z.property; exact ⟨⟨a,b⟩,Subtype.ext e.symm⟩⟩
private def P (m : ℕ) (r : ℤ) : Ideal O := Ideal.span {(m:O),root-r}
private def std (m : ℕ) (r : ℤ) (h : (r : ZMod m) ^ 2 = -41) : T →+* ZMod m where
  toFun x := x.re+x.im*(r:ZMod m)
  map_zero' := by simp
  map_one' := by change ((1:ℤ):ZMod m)+(0:ℤ)*(r:ZMod m)=1; simp
  map_add' x y := by simp; ring
  map_mul' x y := by simp; linear_combination -((x.im:ZMod m)*y.im)*h
private noncomputable def ev (m : ℕ) (r : ℤ) (h : (r : ZMod m) ^ 2 = -41) :=
  (std m r h).comp model.symm.toRingHom
private lemma eOf (m r h) (z : T) : ev m r h (model z)=z.re+z.im*(r:ZMod m) := by
  change std m r h (model.symm (model z))=_; rw [RingEquiv.symm_apply_apply]; rfl
private lemma eroot (m r h) : ev m r h root=(r:ZMod m) := by
  change ev m r h (model (⟨0,1⟩:T))=_; rw [eOf]; simp
private lemma ker (m r h) : RingHom.ker (ev m r h)=P m r := by
  apply le_antisymm
  · intro z hz; obtain ⟨x,rfl⟩ := model.surjective z
    change ev m r h (model x)=0 at hz; rw [eOf] at hz
    have dv : (m:ℤ)∣x.re+x.im*r := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (by push_cast; exact hz)
    obtain ⟨q,hq⟩ := dv
    have E : model x=(q:O)*m+x.im*(root-r) := by
      apply Subtype.ext; change (⟨x.re,x.im⟩:K)=(q:K)*m+x.im*(w-r)
      apply QuadraticAlgebra.ext
      · simpa [w] using (show (x.re:ℚ)=q*m+ -(x.im*r) by
          exact_mod_cast (show x.re=q*m+ -(x.im*r) by linarith only [hq,mul_comm q (m:ℤ)]))
      · simp [w]
    rw [E]; apply (P m r).add_mem <;> apply (P m r).mul_mem_left
    exacts [Ideal.subset_span (Set.mem_insert ..),
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
  · apply Ideal.span_le.mpr; intro z hz; change ev m r h z=0
    rcases hz with e|e
    · rw [e,map_natCast,ZMod.natCast_self]
    · obtain rfl : z=root-r := e; rw [map_sub,eroot,map_intCast,sub_self]
private lemma onto (m r h) : Function.Surjective (ev m r h) := by
  intro z; obtain ⟨t,rfl⟩ := ZMod.intCast_surjective z; exact ⟨t,map_intCast _ _⟩
private lemma normP (m : ℕ) (r : ℤ) [NeZero m] (h : (r : ZMod m) ^ 2 = -41) :
    (P m r).absNorm = m := by
  rw [←ker m r h,Ideal.absNorm_eq_natCard,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (onto m r h)).toEquiv,
    Nat.card_eq_fintype_card,ZMod.card]
private lemma primeP (m : ℕ) (r : ℤ) (h : (r : ZMod m) ^ 2 = -41) (hp : m.Prime) :
    (P m r).IsMaximal := by
  let pm : Fact m.Prime := ⟨hp⟩; rw [←ker m r h]
  exact RingHom.ker_isMaximal_of_surjective _ (onto m r h)
private lemma normEq {I J : Ideal O} (le : I ≤ J) (eq : I.absNorm = J.absNorm)
    (nz : J.absNorm ≠ 0) :
    I = J := by
  obtain ⟨L,hl⟩ := Ideal.dvd_iff_le.mpr le
  rw [hl,map_mul] at eq
  have one : L.absNorm=1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero nz)
    (eq.trans (mul_one _).symm)
  rw [hl,(Ideal.absNorm_eq_one_iff.mp one),Ideal.mul_top]
private lemma merged (m n : ℕ) [NeZero m] [NeZero n] (a b c : ℤ)
    (hm : (a : ZMod m) ^ 2 = -41) (hn : (b : ZMod n) ^ 2 = -41) (hc : (c : ZMod (m * n)) ^ 2 = -41)
    (am : (m : ℤ) ∣ c - a) (bn : (n : ℤ) ∣ c - b) : P m a * P n b = P (m * n) c := by
  apply normEq _ (by rw [map_mul,normP _ _ hm,normP _ _ hn,normP _ _ hc])
    (by rw [normP _ _ hc]; exact mul_ne_zero (NeZero.ne _) (NeZero.ne _))
  rw [P,P,Ideal.span_pair_mul_span_pair]; apply Ideal.span_le.mpr; rw [←ker _ _ hc]
  obtain ⟨u,hu⟩ := am; obtain ⟨v,hv⟩ := bn
  let f := ev (m*n) c hc
  have H : (m:ZMod (m*n))*n=0 := by rw [←Nat.cast_mul,ZMod.natCast_self]
  have U : f (root-a)=m*(u:ZMod (m*n)) := by
    rw [map_sub,eroot,map_intCast]; simpa using congrArg (Int.castRingHom (ZMod (m*n))) hu
  have V : f (root-b)=n*(v:ZMod (m*n)) := by
    rw [map_sub,eroot,map_intCast]; simpa using congrArg (Int.castRingHom (ZMod (m*n))) hv
  intro z hz; change f z=0; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl <;> rw [map_mul] <;> simp only [U,V,map_natCast] <;>
    first | exact H | linear_combination (v:ZMod (m*n))*H | linear_combination (u:ZMod (m*n))*H
          | linear_combination (u:ZMod (m*n))*v*H
private lemma principal (c : ℤ) (n : ℕ) (h : (n : ℤ) = c ^ 2 + 41) :
    P n c = Ideal.span {root-c} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr; intro x hx; rcases hx with e|e
    · rw [e]; change (n:O) ∈ Ideal.span {root-c}; apply Ideal.mem_span_singleton.mpr
      use -root-c; have e : (n:O)=(c:O)^2+41 := by exact_mod_cast h
      linear_combination e+rootSq
    · exact Ideal.subset_span e
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma same (m : ℕ) [NeZero m] (r s : ℤ) (a : (r : ZMod m) ^ 2 = -41)
    (b : (s : ZMod m) ^ 2 = -41) (e : (r : ZMod m) = s) : P m r = P m s := by
  rw [←ker _ _ a,←ker _ _ b]; congr 1; apply RingHom.ext; intro x
  obtain ⟨y,rfl⟩ := model.surjective x
  rw [eOf,eOf,e]
private lemma pairProd (m : ℕ) [NeZero m] (r : ℤ) (h : (r : ZMod m) ^ 2 = -41) :
    P m r*P m (-r)=Ideal.span {(m:O)} := by
  have neg : ((-r:ℤ):ZMod m)^2= -41 := by simpa using h
  have norm : (Ideal.span {(m:O)}).absNorm=m^2 := by
    rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank,QuadraticAlgebra.finrank_eq_two]
  apply normEq _ (by rw [map_mul,normP _ _ h,normP _ _ neg,norm,sq])
    (by rw [norm]; exact pow_ne_zero _ (NeZero.ne m))
  rw [P,P,Ideal.span_pair_mul_span_pair]; apply Ideal.span_le.mpr; intro x hx
  change x ∈ (Ideal.span {(m:O)}:Ideal O); rw [Ideal.mem_span_singleton]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact dvd_mul_right ..
  · exact dvd_mul_right ..
  · exact dvd_mul_left ..
  have d : (m:ℤ)∣ -41-r^2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (by push_cast; rw [h]; ring)
  obtain ⟨k,e⟩ := d; use (k:O); push_cast
  have E : -(41:O)-(r:O)^2=m*k := by exact_mod_cast e
  linear_combination E+rootSq
private abbrev D := P 2 (-1)
private abbrev A := P 3 1
private abbrev B := P 5 (-2)
private abbrev C := P 7 1
private lemma rel2 : D^2=Ideal.span {(2:O)} := by
  rw [sq]; convert pairProd 2 (-1) (by decide +kernel) using 2
  exact same _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
private lemma rel4 : D*A^4=Ideal.span {root+11} := by
  have a : A^2=P 9 (-11) := by rw [sq]; apply merged <;> decide +kernel
  have b : A^4=P 81 (-11) := by rw [show A^4=(A^2)^2 by ring,a,sq]; apply merged <;> decide +kernel
  rw [b,merged 2 81 (-1) (-11) (-11) (by decide) (by decide) (by decide) (by decide) (by decide),
    principal (-11) 162 (by decide)]; norm_num
private lemma rel5 : A^2*B=Ideal.span {root+2} := by
  have a : A^2=P 9 (-2) := by rw [sq]; apply merged <;> decide +kernel
  rw [a,merged 9 5 (-2) (-2) (-2) (by decide) (by decide) (by decide) (by decide) (by decide),
    principal (-2) 45 (by decide)]; norm_num
private lemma rel7 : D*A*C=Ideal.span {root-1} := by
  have a : D*A=P 6 1 := by apply merged <;> decide +kernel
  rw [a,merged 6 7 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide),
    principal 1 42 (by decide)]; norm_num
private noncomputable def cls (J : Ideal O) := if n : J=0 then (1:ClassGroup O) else
  ClassGroup.mk0 ⟨J,mem_nonZeroDivisors_of_ne_zero n⟩
private lemma clmul (J L : Ideal O) (h : J ≠ 0) (k : L ≠ 0) : cls (J * L) = cls J * cls L := by
  simp only [cls,dite_eq_right (mul_ne_zero h k),dite_eq_right h,dite_eq_right k,←map_mul]; rfl
private lemma clpow (J : Ideal O) (h : J ≠ 0) (n : ℕ) : cls (J ^ n) = cls J ^ n := by
  simp only [cls,dite_eq_right (pow_ne_zero _ h),dite_eq_right h,←map_pow]; rfl
private lemma clspan (z : O) : cls (Ideal.span {z})=1 := by
  unfold cls; split <;> first | rfl | exact (ClassGroup.mk0_eq_one_iff _).mpr (by infer_instance)
private lemma pnz {p : ℕ} [NeZero p] (r : ℤ) : P p r≠0 := by
  intro e; have m : (p:O)∈P p r := Ideal.subset_span (Set.mem_insert ..); rw [e] at m
  exact (Nat.cast_ne_zero.mpr (NeZero.ne p) : (p:O)≠0) (Ideal.mem_bot.mp m)
private lemma nonp : cls D≠1 := by
  intro bad; rw [cls,dite_eq_right (pnz _)] at bad
  obtain ⟨z,hz⟩ := (ClassGroup.mk0_eq_one_iff _).mp bad
  have e : D=Ideal.span {z} := hz
  have h := normP 2 (-1) (by decide); change Ideal.absNorm D=2 at h
  rw [e,Ideal.absNorm_span_singleton] at h
  obtain ⟨a,b,ab⟩ := (ints z.val).mp z.property
  have en : Algebra.norm ℤ z=a^2+41*b^2 := by
    apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_norm_int,Algebra.norm_quadraticAlgebra_apply,ab]
    simp [QuadraticAlgebra.norm_def]; ring
  rw [en] at h; have e := congrArg (fun x : ℕ => (x:ℤ)) h
  rw [Int.natCast_natAbs,abs_of_nonneg (by positivity)] at e
  change a^2+41*b^2=2 at e
  by_cases t : b=0
  · subst b; have H := congrArg (Int.castRingHom (ZMod 4)) e; norm_num at H
    exact (by decide +kernel : ∀ x : ZMod 4,x^2≠2) _ H
  · have h := (show 1≤b^2 from sq_pos_of_ne_zero t); nlinarith [sq_nonneg a]
private lemma products : cls D=cls A^4 ∧ cls B=cls A^6 ∧ cls C=cls A^3 ∧ orderOf (cls A)=8 := by
  have d := congrArg cls rel2; rw [clpow _ (pnz _) _,clspan] at d
  have four := congrArg cls rel4
  rw [clmul _ _ (pnz _) (pow_ne_zero _ (pnz _)),clpow _ (pnz _) _,clspan] at four
  have D4 : cls D=cls A^4 := by calc cls D = cls D*(cls D*cls A^4) := by rw [four,mul_one]
                                      _ = _ := by rw [←mul_assoc,←sq,d,one_mul]
  have eight : cls A^8=1 := by rwa [show cls A^8=(cls A^4)^2 from pow_mul (cls A) 4 2,←D4]
  have five := congrArg cls rel5
  rw [clmul _ _ (pow_ne_zero _ (pnz _)) (pnz _),clpow _ (pnz _) _,clspan] at five
  have seven := congrArg cls rel7
  rw [clmul _ _ (mul_ne_zero (pnz _) (pnz _)) (pnz _),clmul _ _ (pnz _) (pnz _),D4,clspan] at seven
  refine ⟨D4,?_,?_,orderOf_eq_of_pow_and_pow_div_prime eight ?_⟩
  · apply mul_left_cancel (a:=cls A^2); rwa [←pow_add,eight]
  · apply mul_left_cancel (a:=cls A^4*cls A); rw [←pow_succ,←pow_add,eight]
    simpa only [pow_succ] using seven
  · intro p hp h; have : p=2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p∣2^3 from h))
    subst p; exact D4 ▸ nonp

private noncomputable abbrev H := Subgroup.zpowers (cls A)
private lemma overMem {p : ℕ} [NeZero p] (hp : p.Prime) (r : ℤ) (e : (r : ZMod p) ^ 2 = -41)
    (base : cls (P p r) ∈ H) {J : Ideal O} (pr : J.IsPrime) (mem : (p : O) ∈ J) : cls J ∈ H := by
  have ne : ((-r:ℤ):ZMod p)^2= -41 := by simpa using e
  have le : P p r*P p (-r)≤J := (pairProd p r e) ▸ (Ideal.span_singleton_le_iff_mem J).mpr mem
  rcases pr.mul_le.mp le with a|a
  · simpa only [←(primeP p r e hp).eq_of_le pr.ne_top a] using base
  · have G := congrArg cls (pairProd p r e)
    rw [clmul _ _ (pnz _) (pnz _),clspan] at G
    have s := H.inv_mem base; rwa [←(primeP p (-r) ne hp).eq_of_le pr.ne_top a,
      show cls (P p (-r))=(cls (P p r))⁻¹ from eq_inv_of_mul_eq_one_left ((mul_comm ..).trans G)]
private lemma smallPrime (J : Ideal O) (nz : J ≠ 0) (pr : J.IsPrime) (b : J.absNorm ≤ 8) :
    cls J ∈ H := by
  have m := Ideal.absNorm_mem J
  have n : J.absNorm≠0 := fun e => nz (Ideal.absNorm_eq_zero_iff.mp e)
  have n₁ : J.absNorm≠1 := fun e => pr.ne_top (Ideal.absNorm_eq_one_iff.mp e)
  have ha := Subgroup.mem_zpowers (cls A)
  have h₂ := overMem Nat.prime_two (-1) (by decide) (products.1.symm ▸ H.pow_mem ha 4) pr
  have h₃ := overMem Nat.prime_three 1 (by decide) ha pr
  have h₅ := overMem (by decide : Nat.Prime 5) (-2) (by decide)
    (products.2.1.symm ▸ H.pow_mem ha 6) pr
  have h₇ := overMem (by decide : Nat.Prime 7) 1 (by decide)
    (products.2.2.1.symm ▸ H.pow_mem ha 3) pr
  generalize hn : J.absNorm=k at m n n₁ b; interval_cases k
  all_goals try first | contradiction | exact h₂ m | exact h₃ m | exact h₅ m | exact h₇ m
  · exact (pr.mem_or_mem (show (2:O)*2∈J by convert m using 1; norm_num)).elim h₂ h₂
  · exact (pr.mem_or_mem (show (2:O)*3∈J by convert m using 1; norm_num)).elim h₂ h₃
  · exact h₂ ((pr.mem_or_mem (show (2:O)*4∈J by convert m using 1; norm_num)).elim id
      (fun z => (pr.mem_or_mem (show (2:O)*2∈J by convert z using 1; norm_num)).elim id id))
private lemma bound (g : ClassGroup O) : ∃ J : (Ideal O)⁰,ClassGroup.mk0 J=g ∧ J.val.absNorm≤8 := by
  obtain ⟨J,e,b⟩ := exists_ideal_in_class_of_norm_le g
  have f : Module.finrank ℚ K=2 := QuadraticAlgebra.finrank_eq_two ..
  rw [f,disc] at b; norm_num at b
  have pl := InfinitePlace.card_add_two_mul_card_eq_rank K; rw [f] at pl
  have u : Real.sqrt 164≤13 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have pow : (4/Real.pi)^InfinitePlace.nrComplexPlaces K≤4/3 := by
    have h : InfinitePlace.nrComplexPlaces K=0 ∨ InfinitePlace.nrComplexPlaces K=1 := by omega
    rcases h with h|h
    · rw [h,pow_zero]; norm_num
    · rw [h,pow_one]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  refine ⟨J,e,?_⟩
  have B : (J.val.absNorm:ℝ)<9 := by
    calc _ ≤ _ := b
         _ ≤ (4/3:ℝ)*(1/2*13) := by gcongr
         _ < _ := by norm_num
  have k : J.val.absNorm<9 := by exact_mod_cast B
  omega
private lemma small (J : Ideal O) (nz : J ≠ 0) (hn : J.absNorm ≤ 8) : cls J ∈ H := by
  let fs := normalizedFactors J
  have members : ∀ L ∈ fs,L≠0 ∧ cls L∈H := by
    intro L h; have p := (Ideal.mem_normalizedFactors_iff nz).mp h
    have n : L≠0 := (prime_of_normalized_factor _ h).ne_zero
    have dv := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors h))
    have pos := Nat.pos_of_ne_zero (fun e => nz (Ideal.absNorm_eq_zero_iff.mp e))
    exact ⟨n,smallPrime _ n p.1 ((Nat.le_of_dvd pos dv).trans hn)⟩
  have aux (l : Multiset (Ideal O)) (h : ∀ L ∈ l,L≠0 ∧ cls L∈H) : l.prod≠0 ∧ cls l.prod∈H := by
    induction l using Multiset.induction_on with
    | empty =>
      simp only [Multiset.prod_zero]; refine ⟨one_ne_zero,?_⟩
      rw [cls,dite_eq_right one_ne_zero]
      exact (show (ClassGroup.mk0 (1:(Ideal O)⁰))∈H by rw [map_one]; exact H.one_mem)
    | cons x l ih =>
      obtain ⟨n,hx⟩ := h x (Multiset.mem_cons_self ..)
      obtain ⟨nz,hl⟩ := ih fun a ha => h a (Multiset.mem_cons_of_mem ha)
      rw [Multiset.prod_cons]; exact ⟨mul_ne_zero n nz,(clmul _ _ n nz).symm ▸ H.mul_mem hx hl⟩
  exact (Ideal.prod_normalizedFactors_eq_self nz) ▸ (aux fs members).2
private lemma generate : H=⊤ := by
  apply top_unique; intro g _; obtain ⟨J,rfl,b⟩ := bound g
  simpa only [cls,dite_eq_right (nonZeroDivisors.coe_ne_zero J)] using
    small J.val (nonZeroDivisors.coe_ne_zero J) b

end MinusFortyOne

open MinusFortyOne NumberField
open scoped nonZeroDivisors
attribute [local instance] MinusFortyOne.noRoot MinusFortyOne.nf

/-- **An order-eight ideal class and the Minkowski generators at discriminant minus 164.**
Let t²=−41 in the quadratic field with integer ring ℤ[t]. Put D=(2,1+t), A=(3,t−1),
B=(5,t+2), and C=(7,t−1). These are prime ideals of norms 2, 3, 5 and 7. The class of A
generates the ordinary class group of order eight. In powers of this generator D, B and C
have exponents 4, 6 and 3. Their conjugate primes have the inverse classes. The determining
relations are D²=(2), DA⁴=(11+t), A²B=(2+t), and DAC=(t−1). D is not principal. The
Minkowski bound gives a representative of norm at most eight in every ideal class.

Source: P. Stevenhagen, *Number Rings*, [Exercise 10, p. 62; Theorem 5.8 and Corollary 5.9, pp. 56–57](https://websites.math.leidenuniv.nl/algebra/ant.pdf#page=62).
The exercise asks for the class number; the generator and relations are derived here. -/
public theorem
    an_order_eight_ideal_class_and_the_minkowski_generators_at_discriminant_minus_164 :
    let K := QuadraticAlgebra ℚ (-41) 0; let O := 𝓞 K
    ∃ t : O,t.val=(⟨0,1⟩:K) ∧ ∃ D A B C : (Ideal O)⁰,
    D.val=Ideal.span {2,t+1} ∧ A.val=Ideal.span {3,t-1} ∧ B.val=Ideal.span {5,t+2} ∧
    C.val=Ideal.span {7,t-1} ∧ D.val.IsPrime ∧ A.val.IsPrime ∧ B.val.IsPrime ∧ C.val.IsPrime ∧
    D.val.absNorm=2 ∧ A.val.absNorm=3 ∧ B.val.absNorm=5 ∧ C.val.absNorm=7 ∧
    D.val^2=Ideal.span {(2:O)} ∧ D.val*A.val^4=Ideal.span {t+11} ∧
    A.val^2*B.val=Ideal.span {t+2} ∧ D.val*A.val*C.val=Ideal.span {t-1} ∧
    ClassGroup.mk0 D=ClassGroup.mk0 A^4 ∧ ClassGroup.mk0 B=ClassGroup.mk0 A^6 ∧
    ClassGroup.mk0 C=ClassGroup.mk0 A^3 ∧ orderOf (ClassGroup.mk0 A)=8 ∧
    Subgroup.zpowers (ClassGroup.mk0 A)=⊤ ∧ Nat.card (ClassGroup O)=8 ∧
    ∀ g : ClassGroup O,∃ J : (Ideal O)⁰,ClassGroup.mk0 J=g ∧ J.val.absNorm≤8 := by
  let L (p : ℕ) [NeZero p] (r : ℤ) : (Ideal O)⁰ := ⟨P p r,mem_nonZeroDivisors_of_ne_zero (pnz r)⟩
  have e (p : ℕ) [NeZero p] (r : ℤ) : ClassGroup.mk0 (L p r)=cls (P p r) := by
    rw [cls,dite_eq_right (pnz _)]
  refine ⟨root,rfl,L 2 (-1),L 3 1,L 5 (-2),L 7 1,by simp [L,P],rfl,by simp [L,P],rfl,
    (primeP _ _ (by decide) (by decide)).isPrime,(primeP _ _ (by decide) (by decide)).isPrime,
    (primeP _ _ (by decide) (by decide)).isPrime,(primeP _ _ (by decide) (by decide)).isPrime,
    normP _ _ (by decide),normP _ _ (by decide),normP _ _ (by decide),normP _ _ (by decide),
    rel2,rel4,rel5,rel7,?_⟩
  simp only [e]; exact ⟨products.1,products.2.1,products.2.2.1,products.2.2.2,generate,
    (orderOf_eq_card_of_zpowers_eq_top generate).symm.trans products.2.2.2,bound⟩

end MetaMathlibExt
