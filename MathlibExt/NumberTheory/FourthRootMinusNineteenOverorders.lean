/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.QuadraticAlgebra
public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.Algebra.QuadraticAlgebra.Integral
import Mathlib.Tactic

namespace MetaMathlibExt
namespace QuarticNineteen
open NumberField
/-- The quadratic coefficient ring with integral generator satisfying g²=g−5. -/
public abbrev G := QuadraticAlgebra ℤ (-5) 1
/-- The imaginary quadratic field of discriminant minus nineteen. -/
public abbrev F := QuadraticAlgebra ℚ (-5) 1
/-- The quartic field with quadratic generator whose square is 2g−1. -/
public abbrev K := QuadraticAlgebra F (⟨-1,2⟩:F) 0
/-- The integral coefficient lattice with basis one, g, t, tg. -/
public abbrev A := QuadraticAlgebra G (⟨-1,2⟩:G) 0
private def eG : G →+* F where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
@[simp] private lemma eGApp (x : G) : eG x=(⟨x.re,x.im⟩:F) := rfl
private def emb : A →+* K where
  toFun z := ⟨eG z.re,eG z.im⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp [map_mul,map_add]
  map_add' x y := by apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp
@[simp] private lemma embApp (x : A) : emb x=(⟨eG x.re,eG x.im⟩:K) := rfl
@[expose] public local instance irrBase : Fact (∀ x : ℚ,x^2≠ -5+1*x) :=
  ⟨fun x h => by nlinarith [sq_nonneg (2*x-1)]⟩
@[expose] public local instance nfBase : NumberField F where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance
@[expose] public local instance irrTop : Fact (∀ x : F,x^2≠(⟨-1,2⟩:F)+0*x) := by
  constructor; intro x h; rw [zero_mul,add_zero] at h
  have e := congrArg QuadraticAlgebra.norm h; rw [map_pow] at e
  have eq : (QuadraticAlgebra.norm x)^2=19 := e.trans (by decide +kernel)
  exact (by decide +kernel : ¬IsSquare (19:ℕ))
    (Rat.isSquare_natCast_iff.mp ⟨_,by simpa [sq] using eq.symm⟩)
@[expose] public local instance nfTop : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.trans F K
private abbrev O := 𝓞 F
private lemma baseInts (z : F) : IsIntegral ℤ z ↔ ∃ a : G,eG a=z := by
  let r : F := ⟨-1,2⟩; have sq : r^2=((-19:ℤ):F) := by decide +kernel
  rw [←show z ∈ integralClosure ℤ F ↔ IsIntegral ℤ z from Iff.rfl,
    mem_integralClosure_iff_of_sq_eq (QuadraticAlgebra.finrank_eq_two ..) sq
      (by rw [←Int.squarefree_natAbs]; decide +kernel) (by decide)]
  simp only [show (-19:ℤ)%4=1 by decide,ite_true,show (1+r)/2=(⟨0,1⟩:F) by decide +kernel]
  constructor
  · rintro ⟨a,b,rfl⟩; use ⟨a,b⟩; apply QuadraticAlgebra.ext <;> simp
  · rintro ⟨a,rfl⟩; use a.re,a.im; apply QuadraticAlgebra.ext <;> simp
local instance tower : @IsScalarTower ℤ O K (inferInstance : Algebra ℤ O).toSMul
    (inferInstance : Algebra O K).toSMul (inferInstance : Algebra ℤ K).toSMul :=
  IsScalarTower.of_algebraMap_eq fun n => by simp
private def base (a : G) : O := ⟨eG a,(baseInts _).mpr ⟨a,rfl⟩⟩
private def t : K := ⟨0,1⟩
private lemma intT : IsIntegral O t := QuadraticAlgebra.isIntegral_omega (R:=O)
  ⟨base (⟨-1,2⟩:G),rfl⟩ ⟨0,map_zero _⟩
private lemma intE (x : A) : IsIntegral ℤ (emb x) := by
  have H (v : G) : IsIntegral O (algebraMap F K (eG v)) := isIntegral_algebraMap (x:=base v)
  have E : emb x=algebraMap F K (eG x.re)+algebraMap F K (eG x.im)*t := by ext <;> simp [t]
  rw [E]; exact isIntegral_trans (A:=O) _ ((H _).add ((H _).mul intT))
private lemma obs (z : K) (iz : IsIntegral ℤ z) : ∃ x y c : G,
    QuadraticAlgebra.trace z=eG x ∧ QuadraticAlgebra.trace (z*t)=eG y ∧
    QuadraticAlgebra.norm z=eG c := by
  have h : IsIntegral O z := iz.tower_top
  obtain ⟨u,a⟩ := QuadraticAlgebra.trace_mem_range_of_isIntegral h
  obtain ⟨v,b⟩ := QuadraticAlgebra.trace_mem_range_of_isIntegral (h.mul intT)
  obtain ⟨w,c⟩ := QuadraticAlgebra.norm_mem_range_of_isIntegral h
  obtain ⟨x,hx⟩ := (baseInts _).mp u.property; obtain ⟨y,hy⟩ := (baseInts _).mp v.property
  obtain ⟨z,hz⟩ := (baseInts _).mp w.property
  exact ⟨x,y,z,a.symm.trans hx.symm,b.symm.trans hy.symm,c.symm.trans hz.symm⟩
private def frac (a b c d : ℤ) : K := ⟨⟨a/2,b/2⟩,⟨c/38,d/38⟩⟩
private lemma cover (z : K) (h : IsIntegral ℤ z) : ∃ a b c d,z=frac a b c d := by
  obtain ⟨x,y,_,A,B,_⟩ := obs z h
  have U := congrArg QuadraticAlgebra.re A; have V := congrArg QuadraticAlgebra.im A
  have W := congrArg QuadraticAlgebra.re B; have Y := congrArg QuadraticAlgebra.im B
  use x.re,x.im,y.re+10*y.im,-2*y.re-y.im
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
    norm_num [frac,t,QuadraticAlgebra.trace_def,
      show (2:F).re=2 from rfl,show (2:F).im=0 from rfl] at U V W Y ⊢ <;>
    linarith only [U,V,W,Y]
private def chk (a b c d : ℤ) := 38∣2*(-c-10*d) ∧ 38∣2*(2*c+d) ∧
  1444∣361*(a^2-5*b^2)+c^2+20*c*d+5*d^2 ∧ 1444∣361*(2*a*b+b^2)-2*c^2-2*c*d+9*d^2
private instance chkDec (a b c d) : Decidable (chk a b c d) := by unfold chk; infer_instance
private lemma necessary (a b c d : ℤ) (h : IsIntegral ℤ (frac a b c d)) : chk a b c d := by
  obtain ⟨_,y,z,_,B,C⟩ := obs _ h
  have U := congrArg QuadraticAlgebra.re B; have V := congrArg QuadraticAlgebra.im B
  have W := congrArg QuadraticAlgebra.re C; have Y := congrArg QuadraticAlgebra.im C
  norm_num [frac,t,QuadraticAlgebra.trace_def,QuadraticAlgebra.norm_def,
    show (2:F).re=2 from rfl,show (2:F).im=0 from rfl] at U V W Y
  refine ⟨⟨y.re,?_⟩,⟨y.im,?_⟩,⟨z.re,?_⟩,⟨z.im,?_⟩⟩
  all_goals apply Int.cast_injective (α:=ℚ); push_cast
  · linear_combination 38*U
  · linear_combination 38*V
  · linear_combination 1444*W
  · linear_combination 1444*Y
private lemma residues : ∀ a b : Fin 2,∀ c d : Fin 38,chk a b c d →
    a.val=0 ∧ b.val=0 ∧ c.val=0 ∧ d.val=0 := by decide +kernel
private lemma full (z : K) : IsIntegral ℤ z ↔ ∃ x : A,emb x=z := by
  constructor
  · intro h; obtain ⟨a,b,c,d,rfl⟩ := cover z h
    let x : A := ⟨⟨a/2,b/2⟩,⟨c/38,d/38⟩⟩
    have E : frac a b c d-emb x=frac (a%2) (b%2) (c%38) (d%38) := by
      have e (a : ℤ) (n : ℕ) (hn : 0<n) : (a:ℚ)/n-(a/(n:ℤ):ℤ)=(a%(n:ℤ):ℤ)/(n:ℚ) := by
        have eq : (a:ℚ)=(a%(n:ℤ):ℤ)+(n:ℚ)*(a/(n:ℤ):ℤ) := by
          exact_mod_cast (Int.emod_add_mul_ediv a n).symm
        field_simp; linarith only [eq]
      apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext
      exacts [e a 2 (by decide),e b 2 (by decide),e c 38 (by decide),e d 38 (by decide)]
    have U := necessary _ _ _ _ (E ▸ (h.sub (intE x)))
    let rem (n : ℕ) (hn : n≠0) (a : ℤ) : Fin n :=
      ⟨(a%(n:ℤ)).toNat,by
        have := Int.emod_lt_of_pos a (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : (0:ℤ)<n); omega⟩
    have val (n : ℕ) (hn : n≠0) (a : ℤ) : ((rem n hn a).val:ℤ)=a%(n:ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn))
    have chk' := residues (rem 2 (by decide) a) (rem 2 (by decide) b)
      (rem 38 (by decide) c) (rem 38 (by decide) d)
      (by simpa only [val,Nat.cast_ofNat] using U)
    obtain ⟨u,v,w,y⟩ := chk'
    have zero (n hn a) (h : (rem n hn a).val=0) : a%(n:ℤ)=0 := by rw [←val n hn a,h]; rfl
    have h₂ (z : ℤ) (h : (rem 2 (by decide) z).val=0) : z%2=0 := zero 2 (by decide) _ h
    have h₃₈ (z : ℤ) (h : (rem 38 (by decide) z).val=0) : z%38=0 := zero 38 (by decide) _ h
    rw [h₂ _ u,h₂ _ v,h₃₈ _ w,h₃₈ _ y] at E
    exact ⟨x,(sub_eq_zero.mp (E.trans (by decide +kernel))).symm⟩
  · rintro ⟨x,rfl⟩; exact intE x

private def u : A := ⟨0,1⟩
private def g : A := ⟨⟨0,1⟩,0⟩
private def v : A := (1+u)*g
private abbrev k := ZMod 2
/-- The four-element field in its quadratic polynomial coordinates. -/
public abbrev Four := QuadraticAlgebra (ZMod 2) 1 1
@[expose] public local instance fourField : Fact (∀ x : ZMod 2,x^2≠1+1*x) := ⟨by decide +kernel⟩
/-- Dual numbers over the four-element field, with square-zero second basis vector. -/
public abbrev Dual := QuadraticAlgebra Four 0 0
private def redG : G →+* Four where
  toFun z := ⟨z.re,z.im⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp [show (5:k)=1 by decide]
private def q : A →+* Dual where
  toFun x := ⟨redG x.re+redG x.im,redG x.im⟩
  map_one' := by decide +kernel
  map_zero' := rfl
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp; ring
  map_mul' x y := by
    have h : redG (⟨-1,2⟩:G)=1 := by decide +kernel
    apply QuadraticAlgebra.ext <;>
      simp [map_add,map_mul,h,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;>
      ring_nf
    simp [show (2:Four)=0 by decide +kernel]
private lemma qG (y : G) : redG y=⟨y.re,y.im⟩ := rfl
private lemma qE (x : A) : q x=⟨redG x.re+redG x.im,redG x.im⟩ := rfl
private def lift4 (x : Four) : G := ⟨x.re.val,x.im.val⟩
private lemma sur4 (x : Four) : redG (lift4 x)=x := by
  apply QuadraticAlgebra.ext <;> simp [qG,lift4]
private lemma sur : Function.Surjective q := fun x => ⟨⟨lift4 (x.re-x.im),lift4 x.im⟩,by
  rw [qE]; apply QuadraticAlgebra.ext <;> simp [sur4]⟩
private def B0 : Subring Dual where
  carrier := {x | x.re.im=0 ∧ x.im.im=0}
  zero_mem' := by decide
  one_mem' := by decide
  add_mem' := by rintro x y ⟨a,b⟩ ⟨c,d⟩; change _=0 ∧ _=0; simp [a,b,c,d]
  neg_mem' := by rintro x ⟨a,b⟩; change _=0 ∧ _=0; simp [a,b]
  mul_mem' := by rintro x y ⟨a,b⟩ ⟨c,d⟩; change _=0 ∧ _=0; simp [a,b,c,d]
private def B1 : Subring Dual where
  carrier := {x | x.re.im=0}
  zero_mem' := by decide
  one_mem' := by decide
  add_mem' := by intro x y a b; change _=0; simp_all
  neg_mem' := by intro x a; change _=0; simp_all
  mul_mem' := by intro x y a b; change x.re.im=0 at a; change y.re.im=0 at b; change _=0; simp [a,b]
private def R := B0.comap q
private def S := B1.comap q
private def P : Ideal A := Ideal.span {2,1+u}
private lemma coords (x : A) :
    x=x.re.re+x.re.im*g+x.im.re*u+x.im.im*(u*g) := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp [g,u]
private lemma baseR : R=Subring.closure {u} := by
  let T := Subring.closure ({u}:Set A)
  have hu : u ∈ T := Subring.subset_closure (Set.mem_singleton _)
  have a : 2*g ∈ T := by
    rw [show 2*g=u*u+1 by decide +kernel]; exact T.add_mem (T.mul_mem hu hu) T.one_mem
  apply le_antisymm
  · intro x hx
    change (q x).re.im=0 ∧ (q x).im.im=0 at hx
    change (x.re.im:k)+x.im.im=0 ∧ (x.im.im:k)=0 at hx
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (show (x.re.im:k)=0 by simpa [hx.2] using hx.1)
    obtain ⟨d,hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hx.2
    have E : x=x.re.re+b*(2*g)+x.im.re*u+d*(u*(2*g)) := by
      calc x = _ := coords x
           _ = _ := by rw [hb,hd]; push_cast; ring
    rw [E]
    exact T.add_mem (T.add_mem (T.add_mem (intCast_mem T _) (T.mul_mem (intCast_mem T _) a))
        (T.mul_mem (intCast_mem T _) hu)) (T.mul_mem (intCast_mem T _) (T.mul_mem hu a))
  · apply Subring.closure_le.mpr; intro x hx; obtain rfl : x=u := hx
    exact (by decide +kernel : (q u).re.im=0 ∧ (q u).im.im=0)
private lemma kerTwice : RingHom.ker q=Ideal.span {(2:A)} := by
  ext x; rw [Ideal.mem_span_singleton]; constructor
  · intro e; change q x=0 at e
    have h (y : A) : q y=0 → (2:ℤ)∣y.re.re ∧ (2:ℤ)∣y.re.im ∧ (2:ℤ)∣y.im.re ∧ (2:ℤ)∣y.im.im := by
      intro z; have h₁ := congrArg QuadraticAlgebra.im z; have h₂ := congrArg QuadraticAlgebra.re z
      change redG y.im=0 at h₁; change redG y.re+redG y.im=0 at h₂; rw [h₁,add_zero] at h₂
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrArg QuadraticAlgebra.re h₂),
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrArg QuadraticAlgebra.im h₂),
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrArg QuadraticAlgebra.re h₁),
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrArg QuadraticAlgebra.im h₁)⟩
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := h x e; use ⟨⟨a,b⟩,⟨c,d⟩⟩
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
      simp [show (2:A).re=(⟨2,0⟩:G) from rfl,show (2:A).im=0 from rfl,
        show (2:G).re=2 from rfl,show (2:G).im=0 from rfl,ha,hb,hc,hd]
  · rintro ⟨y,rfl⟩; change q (2*y)=0; rw [map_mul,show q 2=0 by decide +kernel,zero_mul]
private def eps : Dual := ⟨0,1⟩
private def beta : Four := ⟨0,1⟩
private def all4 : Dual := ⟨beta,0⟩
private def extra : Dual := ⟨0,beta⟩
private lemma images : q u=1+eps ∧ q g=all4 ∧ q v=extra := by decide +kernel
private lemma in0 (x : Dual) : x∈B0 ↔ x.re.im=0 ∧ x.im.im=0 := Iff.rfl
private lemma in1 (x : Dual) : x∈B1 ↔ x.re.im=0 := Iff.rfl
private lemma diagram (V : Subring Dual) (h : B0 ≤ V) : V=B0 ∨ V=B1 ∨ V=⊤ := by
  have he : eps ∈ V := h (show eps∈B0 from (by decide +kernel : eps.re.im=0 ∧ eps.im.im=0))
  have c (s : k) (a : Dual) (m : a∈V) : (if s=0 then 0 else a)∈V := by split <;> simp [m]
  let z₀ (x : Dual) : Dual := ⟨⟨x.re.re,0⟩,⟨x.im.re,0⟩⟩
  have trivial (x : Dual) : z₀ x∈V := h (show z₀ x∈B0 from ⟨rfl,rfl⟩)
  have decomp : ∀ x : Dual,x=z₀ x+(if x.re.im=0 then 0 else all4)+
      (if x.im.im=0 then 0 else extra)  := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; revert a b c d; decide +kernel
  by_cases upper : V≤B1
  · by_cases ext : extra∈V
    · right; left; apply le_antisymm upper; intro x hx; have e := decomp x
      rw [ite_eq_left ((in1 x).mp hx),add_zero] at e; exact e ▸ V.add_mem (trivial x) (c _ _ ext)
    · left; apply le_antisymm _ h; intro x hx; have a := (in1 x).mp (upper hx)
      refine (in0 x).mpr ⟨a,?_⟩; by_contra b; have e := decomp x
      rw [ite_eq_left a,ite_eq_right b,add_zero] at e
      exact ext ((show x-z₀ x=extra by linear_combination e) ▸ V.sub_mem hx (trivial x))
  · right; right; obtain ⟨x,hx,hb⟩ := Set.not_subset.mp upper
    have a : x.re.im≠0 := fun e => hb ((in1 x).mpr e)
    have m := V.sub_mem hx (trivial x)
    have eq := decomp x; rw [ite_eq_right a] at eq
    have M : all4+(if x.im.im=0 then 0 else extra)∈V :=
      (show x-z₀ x=all4+(if x.im.im=0 then 0 else extra) by linear_combination eq) ▸ m
    have E : extra∈V := by
      have t := V.mul_mem he M; split at t <;> exact t
    have A : all4∈V := by simpa only [add_sub_cancel_right] using V.sub_mem M (c x.im.im _ E)
    apply top_unique; intro y _
    exact (decomp y) ▸ V.add_mem (V.add_mem (trivial y) (c _ _ A)) (c _ _ E)

private lemma splitS (x : A) : x∈S ↔ x∈R ∨ x-v∈R := by
  change q x ∈ B1 ↔ q x ∈ B0 ∨ q (x-v) ∈ B0
  rw [map_sub,images.2.2,in1,in0,in0]; generalize q x=y; rcases y with ⟨⟨a,b⟩,⟨c,d⟩⟩
  revert a b c d; decide +kernel
private lemma overorders (V : Subring A) (h : R ≤ V) : V=R ∨ V=S ∨ V=⊤ := by
  have le : B0≤V.map q := by intro y hy; obtain ⟨x,rfl⟩ := sur y; exact ⟨x,h hy,rfl⟩
  have eq : (V.map q).comap q=V := by
    ext x; constructor
    · rintro ⟨y,hy,e⟩; have z : x-y∈R := by
        change q (x-y)∈B0; rw [map_sub,e,sub_self]; exact B0.zero_mem
      simpa only [sub_add_cancel] using V.add_mem (h z) hy
    · intro hx; exact ⟨x,hx,rfl⟩
  rw [←eq]; rcases diagram _ le with a|a|a <;> rw [a]
  exacts [Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)]
private def aug : Dual →+* Four where
  toFun x := x.re
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := by simp
private lemma idealP : RingHom.ker (aug.comp q)=P := by
  apply le_antisymm
  · intro x hx; change (q x).re=0 at hx
    let y := lift4 (q x).im; have hy : redG y=(q x).im := sur4 _
    let a : A := ⟨y,0⟩
    have prod : q (a*(1+u))=q x := by
      rw [map_mul,show q (1+u)=eps by decide +kernel,qE]
      apply QuadraticAlgebra.ext <;> simp [eps,a,hy,hx]
    have H : x-a*(1+u)∈Ideal.span {(2:A)} := by
      rw [←kerTwice]; change q (x-a*(1+u))=0; rw [map_sub,prod,sub_self]
    have le : Ideal.span {(2:A)}≤P :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert ..))
    simpa only [sub_add_cancel] using P.add_mem (le H)
      (P.mul_mem_left a (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · apply Ideal.span_le.mpr; intro x hx; change (q x).re=0; rcases hx with e|e
    · rw [e]; decide +kernel
    · obtain rfl : x=1+u := e; decide +kernel
private lemma psq : P^2=Ideal.span {(2:A)} := by
  let e := 1+u; let J := P*P
  have a : (2:A)∈P := Ideal.subset_span (Set.mem_insert ..)
  have b : e∈P := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have eq : e*e=2*(g+u) := by decide +kernel
  rw [sq]; apply le_antisymm
  · rw [P,Ideal.span_pair_mul_span_pair]; apply Ideal.span_le.mpr; intro x hx
    change x ∈ ({2*2,2*e,e*2,e*e}:Set A) at hx; change x ∈ (Ideal.span {(2:A)}:Ideal A)
    rw [Ideal.mem_span_singleton]; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    exacts [dvd_mul_right ..,dvd_mul_right ..,dvd_mul_left ..,⟨_,eq⟩]
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    let c := 1+(g+1)*u
    have div : (2:A)∣c*(g+u)-1 := by
      rw [←Ideal.mem_span_singleton,←kerTwice]; change q (c*(g+u)-1)=0; decide +kernel
    obtain ⟨v,hv⟩ := div
    have t := J.sub_mem (J.mul_mem_left c (show e*e∈J from Ideal.mul_mem_mul b b))
      (J.mul_mem_left v (show (2:A)*2∈J from Ideal.mul_mem_mul a a))
    exact (show c*(e*e)-v*(2*2)=2 by rw [eq]; linear_combination 2*hv) ▸ t
private lemma conductor0 (x : A) : (∀ y : A,x*y∈R) ↔ x∈Ideal.span {(2:A)} := by
  rw [←kerTwice]; change (∀ y : A,q (x*y)∈B0) ↔ q x=0
  simp only [map_mul,in0]
  rw [←sur.forall (p:=fun w => (q x*w).re.im=0 ∧ (q x*w).im.im=0)]
  generalize q x=z
  rcases z with ⟨⟨a,b⟩,⟨c,d⟩⟩
  constructor
  · intro H; have h := H all4; have j := H 1; revert h j; clear H; revert a b c d; decide +kernel
  · intro eq y; rw [eq,zero_mul]; exact ⟨rfl,rfl⟩
private lemma conductor1 (x : A) : (∀ y : A,x*y∈S) ↔ x∈P := by
  rw [←idealP]; change (∀ y : A,q (x*y)∈B1) ↔ (q x).re=0
  simp only [map_mul,in1]
  rw [←sur.forall (p:=fun w => (q x*w).re.im=0)]
  generalize q x=z; rcases z with ⟨⟨a,b⟩,c⟩
  constructor
  · intro H; have h := H all4; have j := H 1; revert h j; clear H
    rcases c with ⟨c,d⟩; revert a b c d; decide +kernel
  · intro e y; change (⟨a,b⟩:Four)=0 at e; change ((⟨a,b⟩:Four)*y.re+0*_*_).im=0; rw [e]; simp
private def parity : A →+ k × k where
  toFun x := ((q x).re.im,(q x).im.im)
  map_zero' := by simp
  map_add' x y := by simp
private lemma ontoP : Function.Surjective parity := by
  rintro ⟨a,b⟩; obtain ⟨x,hx⟩ := sur (⟨⟨0,a⟩,⟨0,b⟩⟩:Dual); use x
  change ((q x).re.im,(q x).im.im)=(a,b); rw [hx]
private lemma idx : R.toAddSubgroup.relIndex S.toAddSubgroup=2 ∧ S.toAddSubgroup.index=2 := by
  let f := (AddMonoidHom.fst k k).comp parity
  have ontoF : Function.Surjective f := fun a => by
    obtain ⟨x,e⟩ := ontoP (a,0); exact ⟨x,congrArg Prod.fst e⟩
  have eqR : R.toAddSubgroup=parity.ker := by
    ext x; change _ ↔ parity x=0; rw [Prod.ext_iff]; rfl
  have eqS : S.toAddSubgroup=f.ker := rfl
  have r : R.toAddSubgroup.index=4 := by
    rw [eqR,AddSubgroup.index_ker,parity.range_eq_top_of_surjective ontoP,
      AddSubgroup.card_top,Nat.card_prod]; simp [k]
  have s : S.toAddSubgroup.index=2 := by
    rw [eqS,AddSubgroup.index_ker,f.range_eq_top_of_surjective ontoF,
      AddSubgroup.card_top]; simp [k]
  have h := AddSubgroup.relIndex_mul_index
    (show R.toAddSubgroup≤S.toAddSubgroup from fun x hx => ((splitS x).mpr (Or.inl hx)))
  rw [s,r] at h; exact ⟨by omega,s⟩
private noncomputable def normalize : A ≃+* 𝓞 K := RingEquiv.ofBijective
  (emb.codRestrict (integralClosure ℤ K).toSubring intE) ⟨by
    intro x y h; have e := congrArg Subtype.val h
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext
    all_goals first | exact Int.cast_injective (α:=ℚ) (congrArg (fun z : K => z.re.re) e)
                    | exact Int.cast_injective (α:=ℚ) (congrArg (fun z : K => z.re.im) e)
                    | exact Int.cast_injective (α:=ℚ) (congrArg (fun z : K => z.im.re) e)
                    | exact Int.cast_injective (α:=ℚ) (congrArg (fun z : K => z.im.im) e),by
    intro z; obtain ⟨x,hx⟩ := (full z.val).mp z.property; exact ⟨x,Subtype.ext hx⟩⟩

end QuarticNineteen

open QuarticNineteen NumberField
attribute [local instance] QuarticNineteen.irrBase QuarticNineteen.nfBase
  QuarticNineteen.irrTop QuarticNineteen.nfTop QuarticNineteen.fourField

/-- **The three orders and their dyadic conductors in the fourth root of minus nineteen.**
For t⁴=−19 put g=(1+t²)/2. The full integer ring O has basis 1, g, t, tg. Between ℤ[t] and O
there is just one strict intermediate order, obtained by adding the integer multiples of
(1+t)g. Both adjacent additive indices are two. The quotient by 2O is the ring of dual numbers
over the four-element field; writing ε=1+t, the two smaller orders have images 𝔽₂+𝔽₂ε and
𝔽₂+𝔽₄ε. Their conductors are respectively 2O and the prime P=(2,1+t), with P²=2O and
residue field of order four.

Source: P. Stevenhagen, *Number Rings*, [Exercises 25 and 32, p. 51](https://websites.math.leidenuniv.nl/algebra/ant.pdf#page=51).
The intermediate order and the conductor calculations are deductions from the normalization. -/
public theorem
    the_three_orders_and_their_dyadic_conductors_in_the_fourth_root_of_minus_nineteen :
    let t : A := ⟨0,1⟩; let g : A := ⟨⟨0,1⟩,0⟩; let R := Subring.closure ({t}:Set A)
    let P := Ideal.span ({2,1+t}:Set A); let v := (1+t)*g
    t^4= -19 ∧ 2*g=1+t^2 ∧ (∃ f : A ≃+* 𝓞 K,∀ z,(f z).val=⟨⟨z.re.re,z.re.im⟩,⟨z.im.re,z.im.im⟩⟩) ∧
    ∃ S : Subring A, (∀ x,x∈S ↔ x∈R ∨ x-v∈R) ∧ (∀ V : Subring A,R≤V → V=R ∨ V=S ∨ V=⊤) ∧
      R.toAddSubgroup.relIndex S.toAddSubgroup=2 ∧ S.toAddSubgroup.index=2 ∧
      (∀ x,(∀ y,x*y∈R) ↔ x∈Ideal.span {(2:A)}) ∧ (∀ x,(∀ y,x*y∈S) ↔ x∈P) ∧
      P.IsMaximal ∧ P^2=Ideal.span {(2:A)} ∧ Nonempty ((A ⧸ P) ≃+* Four) ∧
      ∃ q : A →+* Dual,Function.Surjective q ∧ RingHom.ker q=Ideal.span {(2:A)} ∧
        q t=1+⟨0,1⟩ ∧ q g=⟨⟨0,1⟩,0⟩ ∧ (∀ x,x∈R ↔ (q x).re.im=0 ∧ (q x).im.im=0) ∧
        (∀ x,x∈S ↔ (q x).re.im=0) := by
  have h : Function.Surjective (aug.comp q) := fun a => by
    obtain ⟨x,hx⟩ := sur (⟨a,0⟩:Dual); exact ⟨x,congrArg QuadraticAlgebra.re hx⟩
  refine ⟨by decide +kernel,by decide +kernel,⟨normalize,fun _ => rfl⟩,S,?_⟩
  have maxP : P.IsMaximal := by rw [←idealP]; exact RingHom.ker_isMaximal_of_surjective _ h
  have iso : Nonempty ((A ⧸ P) ≃+* Four) := by
    rw [←idealP]; exact ⟨RingHom.quotientKerEquivOfSurjective h⟩
  have all := And.intro splitS (And.intro overorders (And.intro idx.1 (And.intro idx.2
    (And.intro conductor0 (And.intro conductor1 (And.intro maxP (And.intro psq (And.intro iso
      (show ∃ f : A →+* Dual,Function.Surjective f ∧ RingHom.ker f=Ideal.span {(2:A)} ∧
        f u=1+eps ∧ f g=all4 ∧ (∀ x,x∈R ↔ (f x).re.im=0 ∧ (f x).im.im=0) ∧
        (∀ x,x∈S ↔ (f x).re.im=0) from
          ⟨q,sur,kerTwice,images.1,images.2.1,fun _ => Iff.rfl,fun _ => Iff.rfl⟩)))))))))
  rw [baseR] at all; exact all

end MetaMathlibExt
