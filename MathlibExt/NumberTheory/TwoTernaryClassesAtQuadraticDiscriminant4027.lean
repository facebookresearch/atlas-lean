/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic

/-! # Two independent classes of order three at quadratic discriminant −4027 -/

namespace MetaMathlibExt
open NumberField Module Ideal
open scoped nonZeroDivisors
private lemma sf : Squarefree (-4027:ℤ) := by
  rw [← Int.squarefree_natAbs]; exact (by norm_num : Nat.Prime 4027).squarefree
private abbrev forms : Finset (ℤ × ℤ × ℤ) :=
  {(1,1,1007),(13,9,79),(13,-9,79),(17,11,61),(17,-11,61),(19,1,53),(19,-1,53),
    (29,27,41),(29,-27,41)}
private lemma table : reducedFormsOfDiscriminant (-4027)=forms := by
  ext ⟨a,b,c⟩; rw [GaussClassNumberTotient.mem_reducedForms]; constructor
  · rintro ⟨R,D⟩; change b^2-4*a*c= -4027 at D
    have lo := R.pos; have ub := R.le; have bl := R.neg_le; have bu := R.le_of_abs_le
    change -a≤b at bl; change b≤a at bu; change a≤c at ub; change 0<a at lo
    have BB : b^2≤a^2 := by simpa using sq_le_sq' bl bu
    have aa : a≤36 := by nlinarith [mul_nonneg lo.le (sub_nonneg.mpr ub),sq_nonneg (a-37)]
    have C : c=(b^2+4027)/(4*a) := by
      rw [show b^2+4027=c*(4*a) by linear_combination D]
      exact (Int.mul_ediv_cancel c (by omega : 4*a≠0)).symm
    have certify : ∀ i : Fin 37, ∀ j : Fin 73,
        let a : ℤ := i.val; let b : ℤ := j.val-36; let c := (b^2+4027)/(4*a)
        0<a → -a≤b → b≤a → a≤c → ((|b|=a ∨ a=c) → 0≤b) → b^2-4*a*c= -4027 → (a,b,c)∈forms :=
            by decide +kernel
    let i : Fin 37 := ⟨a.toNat,by omega⟩; let j : Fin 73 := ⟨(b+36).toNat,by omega⟩
    have H := certify i j
    dsimp only [i,j] at H
    rw [Int.toNat_of_nonneg lo.le,Int.toNat_of_nonneg (by omega : 0≤b+36),add_sub_cancel_right,
        ← C] at H
    exact H lo bl bu ub R.boundary D
  · intro h; simp only [forms,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h|h|h|h|h|h|h <;> simp_all only [Prod.mk.injEq] <;> obtain ⟨rfl,rfl,rfl⟩ :=
        h <;> unfold BinaryQuadraticForm.IsGaussReduced <;> decide +kernel

private lemma cardinal {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2)
    {s : 𝓞 K} (hs : s ^ 2 = -4027) : classNumber K=9 := by
  have h : (s:K)^2= -4027 := by exact_mod_cast congrArg Subtype.val hs
  have D : discr K = -4027 := by
    simpa using discr_eq_of_sq_eq hk (m:= -4027) (by simpa using h) sf (by decide)
  obtain ⟨δ,H⟩ := exists_sq_eq_discr hk; rw [D] at H
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let r : ℂ := Complex.I*(Real.sqrt 4027:ℝ)
  have rs : r^2= -4027 := by
    dsimp only [r]; rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have B : (σ δ)^2=r^2 := by rw [← map_pow,H,map_intCast,rs]; norm_num
  obtain ⟨γ,G,T⟩ : ∃ γ : K, γ^2=discr K ∧ σ γ=r := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ B with b|b
    · exact ⟨δ,D ▸ H,b⟩
    · exact ⟨-δ,by simpa [D] using H,by simp [b]⟩
  have A := natCard_classGroup_integralClosure_eq_gaussClassNumber (K:=K) (D:=discr K)
    (by omega) σ G (by simpa [r,D] using T) (mem_integralClosure_iff_of_sq_eq_discr hk G)
  rw [classNumber,← Nat.card_eq_fintype_card]; change Nat.card (ClassGroup (integralClosure ℤ K))=9
  rw [A,D,gaussClassNumber,table]; decide +kernel

private abbrev A := QuadraticAlgebra ℤ (-1007) 1
private lemma omegaEquiv {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2)
    (w : 𝓞 K) (W : w ^ 2 = w - 1007) : ∃ e : A ≃+* 𝓞 K, e QuadraticAlgebra.omega=w := by
  let f := QuadraticAlgebra.lift (R:=ℤ) (a:= -1007) (b:=1) (A:=𝓞 K) ⟨w,by
    simp [zsmul_eq_mul,← sq,W]; ring⟩
  have val (z : A) : f z=z.re+z.im*w := by rw [QuadraticAlgebra.lift_apply_apply]; simp
  have rel : (2*(w:K)-1)^2=((-4027:ℤ):K) := by
    have h : (w:K)^2=(w:K)-1007 := by exact_mod_cast congrArg Subtype.val W
    push_cast; linear_combination 4*h
  have inj : Function.Injective f := by
    intro x y h; let z := x-y; have Z : f z=0 := by dsimp [z]; rw [map_sub,h,sub_self]
    rw [val] at Z
    have N : ((z.re:𝓞 K)^2+z.re*z.im+1007*(z.im:𝓞 K)^2)=0 := by
      linear_combination ((z.re:𝓞 K)+z.im*(1-w))*Z+z.im^2*W
    have E : z.re^2+z.re*z.im+1007*z.im^2=0 := by exact_mod_cast N
    have I : z.im=0 := by nlinarith [sq_nonneg (2*z.re+z.im),sq_nonneg z.im]
    have R : z.re=0 := by rw [I] at E; nlinarith
    exact sub_eq_zero.mp (show z=0 from QuadraticAlgebra.ext R I)
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨a,b,B⟩ := (mem_integralClosure_iff_of_sq_eq hk rel sf (by decide) x).mp x.property
    refine ⟨⟨a,b⟩,RingOfIntegers.ext ?_⟩; rw [val]; change (a:K)+b*(w:K)=x; norm_num at B
    exact B.symm
  exact ⟨RingEquiv.ofBijective f.toRingHom ⟨inj,sur⟩,by
    change f _=_; rw [val]; simp [QuadraticAlgebra.omega]⟩
private abbrev L {S : Type*} [CommRing S] (w : S) (m k : ℤ) := span ({(m:S),w-k}:Set S)
private lemma shift {S : Type*} [CommRing S] (w : S) (m k j c : ℤ) (h : k - j = c * m) :
    L w m j=L w m k := by
  have T : w-j=(w-k)+(c:S)*m := by
    have E := congrArg (Int.cast : ℤ → S) h; push_cast at E; linear_combination E
  dsimp only [L]; rw [T,Ideal.span_pair_add_mul_left]
private lemma principal {S : Type*} [CommRing S] (w : S) (W : w ^ 2 = w - 1007) (k m : ℤ)
    (h : k ^ 2 - k + 1007 = m) :
    L w m k=span {w-k} := by
  apply le_antisymm (span_le.mpr ?_) ((span_singleton_le_iff_mem _).mpr (subset_span (by simp)))
  rintro s (rfl|s)
  · apply mem_span_singleton.mpr; refine ⟨1-w-k,?_⟩
    have E : (k:S)^2-k+1007=m := by simpa using congrArg (Int.cast : ℤ → S) h
    linear_combination W-E
  · obtain rfl := Set.mem_singleton_iff.mp s; exact mem_span_singleton_self _
private lemma primeL {K : Type*} [Field K] [NumberField K] (w : 𝓞 K)
  (e : A ≃+* 𝓞 K) (F : e QuadraticAlgebra.omega = w) (p : ℕ) (k : ℤ) (pr : p.Prime)
      (h : (k : ZMod p) * (k : ZMod p) = -1007 + k) :
    (L w p k).IsPrime := by
  let _ : Fact p.Prime := ⟨pr⟩
  let f := QuadraticAlgebra.lift (R:=ℤ) (a:= -1007) (b:=1) (A:=ZMod p) ⟨(k:ZMod p),by simpa using h⟩
  let g := f.toRingHom.comp e.symm.toRingHom
  have val (z : A) : g (e z)=z.re+z.im*(k:ZMod p) := by
    change f (e.symm (e z))=_; rw [e.symm_apply_apply,QuadraticAlgebra.lift_apply_apply]; simp
  have GW : g w=(k:ZMod p) := by rw [← F,val]; simp [QuadraticAlgebra.omega]
  have ker : L w p k=RingHom.ker g := by
    apply le_antisymm (span_le.mpr ?_) ?_
    · rintro x (rfl|T)
      · change g ((p:ℤ):𝓞 K)=0; rw [map_intCast]; simp
      · obtain rfl := Set.mem_singleton_iff.mp T; change g (w-k)=0
        rw [map_sub,GW,map_intCast,sub_self]
    · intro x X; obtain ⟨z,rfl⟩ := e.surjective x; rw [RingHom.mem_ker,val] at X
      have zero : ((z.re+z.im*k:ℤ):ZMod p)=0 := by push_cast; exact X
      obtain ⟨j,J⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
      have formula : e z=(z.re:𝓞 K)+z.im*w := by
        rw [← F,← map_intCast e,← map_intCast e,← map_mul,← map_add]; apply congrArg e
        apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.omega]
      have D : e z=(j:𝓞 K)*p+z.im*(w-k) := by
        rw [formula]; have jj := congrArg (Int.cast : ℤ → 𝓞 K) J; push_cast at jj
        linear_combination jj
      rw [D]; apply Ideal.add_mem
      · apply Ideal.mul_mem_left; exact subset_span (by simp)
      · exact (L w p k).mul_mem_left _ (subset_span (by simp))
  rw [ker]; exact RingHom.ker_isPrime _

private lemma step {S : Type*} [CommRing S] (w : S) (W : w ^ 2 = w - 1007) (k p m t r s : ℤ)
    (N : k ^ 2 - k + 1007 = t * (m * p)) (U : r * (1 - 2 * k) + s * p =
        1) : L w m k*L w p k=L w (m*p) k := by
  let z := w-(k:S); let A := L w m k; let B := L w p k; let J := L w (m*p) k
  have n : (m:S)*p∈J := by exact_mod_cast (show ((m*p:ℤ):S)∈J from subset_span (by simp))
  have im : (m:S)∈A := subset_span (by simp); have ip : (p:S)∈B := subset_span (by simp)
  have az : z∈A := subset_span (by simp [z])
  have bz : z∈B := subset_span (by simp [z])
  have jz : z∈J := subset_span (by simp [z])
  have zz : z*z=(1-2*(k:S))*z-(t:S)*((m:S)*p) := by
    have eq := congrArg (Int.cast : ℤ → S) N
    push_cast at eq
    dsimp only [z]
    linear_combination W-eq
  apply le_antisymm
  · rw [L,L,span_pair_mul_span_pair]; apply span_le.mpr; rintro x (rfl|rfl|rfl|x)
    · exact n
    · exact J.mul_mem_left _ jz
    · exact J.mul_mem_right _ jz
    · obtain rfl := Set.mem_singleton_iff.mp x
      exact zz ▸ J.sub_mem (J.mul_mem_left _ jz) (J.mul_mem_left _ n)
  · apply span_le.mpr; rintro x (rfl|x)
    · simpa using mul_mem_mul im ip
    · obtain rfl := Set.mem_singleton_iff.mp x
      have y := (A*B).add_mem (mul_mem_mul az bz) ((A*B).mul_mem_left (t:S) (mul_mem_mul im ip))
      have eq : z*z+(t:S)*(m*p)=(1-2*(k:S))*z := by linear_combination zz
      rw [eq] at y; have e := congrArg (Int.cast : ℤ → S) U; push_cast at e
      have f : z=(r:S)*((1-2*k)*z)+(s:S)*(z*p) := by linear_combination -z*e
      change z∈A*B
      rw [f]
      exact (A*B).add_mem ((A*B).mul_mem_left _ y) ((A*B).mul_mem_left _ (mul_mem_mul az ip))
private lemma cube {S : Type*} [CommRing S] (w : S) (W : w ^ 2 = w - 1007) (k p r s : ℤ)
    (N : k ^ 2 - k + 1007 = p ^ 3) (U : r * (1 - 2 * k) + s * p = 1) : (L w p k)^3=span {w-k} := by
  rw [pow_succ,pow_two,step w W k p p p r s (by linear_combination N) U,
    step w W k p (p*p) 1 r s (by linear_combination N) U,principal w W _ _
        (by linear_combination N)]
private lemma iso {G : Type*} [CommGroup G] [Finite G] (x y : G) (card : Nat.card G = 9)
    (X : x ^ 3 = 1) (Y : y ^ 3 = 1) (x0 : x ≠ 1) (y0 : y ≠ 1) (xy : x * y ≠ 1)
    (xy2 : x * y ^ 2 ≠ 1) :
    ∃ e : Multiplicative (ZMod 3 × ZMod 3) ≃* G,
      e (Multiplicative.ofAdd (1,0))=x ∧ e (Multiplicative.ofAdd (0,1))=y := by
  let red (g : G) (H : g^3=1) (n : ℕ) : g^(n%3)=g^n := by
    conv_rhs => rw [← Nat.mod_add_div n 3,pow_add,pow_mul,H,one_pow,mul_one]
  let f : Multiplicative (ZMod 3 × ZMod 3) →* G := {
    toFun := fun t ↦ x^t.toAdd.1.val*y^t.toAdd.2.val
    map_one' := by change x^0*y^0=1; simp
    map_mul' := by intro a b; change x^(a.toAdd.1+b.toAdd.1).val*y^(a.toAdd.2+b.toAdd.2).val=_
                   rw [ZMod.val_add,ZMod.val_add,red _ X,red _ Y,pow_add,pow_add]; ac_rfl }
  have x2 : x^2≠1 := fun h ↦ x0 (by simpa [pow_succ x 2,h] using X)
  have y2 : y^2≠1 := fun h ↦ y0 (by simpa [pow_succ y 2,h] using Y)
  have T (a b : Fin 3) (m : x^a.val*y^b.val=1) : a=0 ∧ b=0 := by
    fin_cases a <;> fin_cases b <;> norm_num at m ⊢ <;> try contradiction
    · apply xy2; calc
        x*y^2 = (x*y^2)*x^3 := by rw [X,mul_one]
        _ = (x^2*y)^2 := by simp only [pow_succ,pow_zero,one_mul]; ac_rfl
        _ = 1 := by rw [m,one_pow]
    · apply xy; calc
        x*y = (x*y)*(x^2*y^2) := by rw [m,mul_one]
        _ = x^3*y^3 := by simp only [pow_succ,pow_zero,one_mul]; ac_rfl
        _ = 1 := by rw [X,Y,one_mul]
  have inj : Function.Injective f := (injective_iff_map_eq_one f).mpr (by
    intro a h; obtain ⟨u,v⟩ := T a.toAdd.1 a.toAdd.2 h
    exact congrArg Multiplicative.ofAdd (Prod.ext u v))
  have size : Nat.card (Multiplicative (ZMod 3 × ZMod 3))=Nat.card G := by
    rw [card]
    change Nat.card (ZMod 3 × ZMod 3)=9
    rw [Nat.card_eq_fintype_card]
    decide
  exact ⟨MulEquiv.ofBijective f ⟨inj,(Finite.injective_iff_surjective_of_equiv (Finite.card_eq.mp
      size).some).mp inj⟩,
    by change x^1*y^0=x; simp,by change x^0*y^1=y; simp⟩

/-- **Two primes generate the quadratic class group of discriminant −4027.**
For $w=(1+\sqrt{-4027})/2$, the primes at $w=5$ modulo 13 and $w=6$ modulo 17
have principal cubes generated by $34+w$ and $62+w$. Their classes give independent
coordinates of order three.

Source: K. Conrad, [*Ideal classes and the Kronecker bound*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgroupKronecker.pdf),
§4, Table 3, p. 12, for the group structure. The two generators, principal cubes and
identification by reduced forms are derived here. -/
public theorem the_primes_above_thirteen_and_seventeen_generate_the_minus_4027_quadratic_class_group
    {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2) (w : 𝓞 K) (W : w ^ 2 = w - 1007) :
    reducedFormsOfDiscriminant (-4027)={(1,1,1007),(13,9,79),(13,-9,79),(17,11,61),(17,-11,61),
      (19,1,53),(19,-1,53),(29,27,41),(29,-27,41)} ∧
    ∃ p q : (Ideal (𝓞 K))⁰, p.val=span ({13,w-5}:Set (𝓞 K)) ∧ q.val=span ({17,w-6}:Set (𝓞 K)) ∧
      p.val.IsPrime ∧ q.val.IsPrime ∧ p.val^3=span {34+w} ∧ q.val^3=span {62+w} ∧
      ∃ e : Multiplicative (ZMod 3 × ZMod 3) ≃* ClassGroup (𝓞 K),
        e (Multiplicative.ofAdd (1,0))=ClassGroup.mk0 p ∧
        e (Multiplicative.ofAdd (0,1))=ClassGroup.mk0 q := by
  classical
  have nz (m k : ℤ) (h : m≠0) : L w m k∈(Ideal (𝓞 K))⁰ := by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr; intro Z
    have M : (m:𝓞 K)∈L w m k := subset_span (by simp); rw [Z] at M; exact h (Int.cast_eq_zero.mp M)
  let p : (Ideal (𝓞 K))⁰ := ⟨L w 13 5,nz _ _ (by decide)⟩
  let q : (Ideal (𝓞 K))⁰ := ⟨L w 17 6,nz _ _ (by decide)⟩
  have P : p.val^3=span {34+w} := by
    change L w 13 5^3=_
    rw [shift w 13 (-34) 5 (-3) (by decide),cube w W _ _ (-3) 16 (by decide) (by decide)]
    norm_num [sub_neg_eq_add,add_comm]
  have Q : q.val^3=span {62+w} := by
    change L w 17 6^3=_
    rw [shift w 17 (-62) 6 (-4) (by decide),cube w W _ _ 3 (-22) (by decide) (by decide)]
    norm_num [sub_neg_eq_add,add_comm]
  obtain ⟨e,F⟩ := omegaEquiv hk w W
  let n : 𝓞 K →* ℤ := QuadraticAlgebra.norm.comp e.symm.toMonoidHom
  have V (x : 𝓞 K) : n x=let t := e.symm x; t.re^2+t.re*t.im+1007*t.im^2 := by
    change QuadraticAlgebra.norm (e.symm x)=_; rw [QuadraticAlgebra.norm_def]; ring
  have cN (i : ℤ) : n (i+w)=i^2+i+1007 := by
    rw [V,← F,map_add,map_intCast,RingEquiv.symm_apply_apply]
    change (i+0)^2+(i+0)*(0+1)+1007*(0+1)^2=_
    ring
  let cl := ClassGroup.mk0 (R:=𝓞 K)
  have avoid (a b N : ℕ) (E : (13^a*17^b)=N) (bad : N∈({13,17,221,
      3757}:Finset ℕ)) : cl p^a*cl q^b≠1 := by
    rw [← map_pow,← map_pow,← map_mul]
    intro he
    obtain ⟨x,X⟩ := (ClassGroup.mk0_eq_one_iff (p^a*q^b).prop).mp he
    change p.val^a*q.val^b=span {x} at X
    have red (I : Ideal (𝓞 K)) (a : ℕ) : (I^a)^3=(I^3)^a := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    have T := congrArg (·^3) X
    rw [mul_pow,red,red,P,Q,span_singleton_pow,span_singleton_pow,
        span_singleton_mul_span_singleton,span_singleton_pow] at T
    have J := Int.associated_iff_natAbs.mp ((span_singleton_eq_span_singleton.mp T).map n)
    have Pn : n (34+w)=13^3 := by simpa using cN 34
    have Qn : n (62+w)=17^3 := by simpa using cN 62
    rw [map_mul,map_pow,map_pow,map_pow,Pn,Qn,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
        Int.natAbs_pow] at J
    have K : N^3=(n x).natAbs^3 := by
      rw [← E]; calc
        (13^a*17^b)^3=((13:ℕ)^3)^a*(17^3)^b := by
          rw [mul_pow]
          congr 1 <;> rw [← pow_mul,← pow_mul,Nat.mul_comm]
        _ = _ := by norm_num at J ⊢; exact J
    have CN := Nat.pow_left_inj (by decide : 3 ≠ 0) |>.mp K
    let u := (e.symm x).re; let v := (e.symm x).im
    have NN : n x=u^2+u*v+1007*v^2 := V x
    have non : 0≤n x := by nlinarith [sq_nonneg (2*u+v),sq_nonneg v]
    have ZN : (N:ℤ)=u^2+u*v+1007*v^2 := by rw [CN,Int.natAbs_of_nonneg non,NN]
    simp only [Finset.mem_insert,Finset.mem_singleton] at bad
    have bound : (N:ℤ)≤3757 := by rcases bad with rfl|rfl|rfl|rfl <;> norm_num
    have vlim : -1≤v ∧ v≤1 := by
      constructor <;> by_contra! h
      · nlinarith only [sq_nonneg (2*u+v),ZN,bound,mul_nonneg (show 0≤ -v-2 by omega)
          (show 0≤ -v+2 by omega)]
      · nlinarith only [sq_nonneg (2*u+v),ZN,bound,mul_nonneg (show 0≤v-2 by omega)
          (show 0≤v+2 by omega)]
    have hlim : -65≤u ∧ u≤65 := by
      constructor <;> by_contra! h <;> rcases vlim with ⟨l,
          r⟩ <;> interval_cases v <;> nlinarith [sq_nonneg (u-66),sq_nonneg (u+66)]
    have cert : ∀ i : Fin 131, ∀ j : Fin 3, let a : ℤ := i.val-65; let b : ℤ := j.val-1
        a^2+a*b+1007*b^2∉({13,17,221,3757}:Finset ℤ) := by decide +kernel
    have BB := cert ⟨(u+65).toNat,by omega⟩ ⟨(v+1).toNat,by omega⟩
    dsimp only at BB
    rw [Int.toNat_of_nonneg (by omega : 0≤u+65),Int.toNat_of_nonneg (by omega : 0≤v+1),
        add_sub_cancel_right,add_sub_cancel_right,← ZN] at BB
    apply BB; rcases bad with rfl|rfl|rfl|rfl <;> decide
  have X : cl p^3=1 := by rw [← map_pow,ClassGroup.mk0_eq_one_iff]; exact ⟨_,P⟩
  have Y : cl q^3=1 := by rw [← map_pow,ClassGroup.mk0_eq_one_iff]; exact ⟨_,Q⟩
  have C := cardinal hk (s:=2*w-1) (by linear_combination 4*W)
  have size : Nat.card (ClassGroup (𝓞 K))=9 := by rw [Nat.card_eq_fintype_card]; exact C
  refine ⟨table,p,q,by simp [p,L],by simp [q,L],primeL w e F 13 5 (by decide) (by decide),
      primeL w e F 17 6 (by decide) (by decide),P,Q,iso _ _ size X Y ?_ ?_ ?_ ?_⟩
  · simpa using avoid 1 0 13 (by decide) (by decide)
  · simpa using avoid 0 1 17 (by decide) (by decide)
  · simpa using avoid 1 1 221 (by decide) (by decide)
  · simpa using avoid 1 2 3757 (by decide) (by decide)

end MetaMathlibExt
