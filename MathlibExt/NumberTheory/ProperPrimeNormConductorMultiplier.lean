/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticUnitsModConductor
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
public import MathlibExt.NumberTheory.NumberField.OrderOfConductor
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

/-!
# Prime-norm ideals of quadratic orders

A quotient of prime cardinality canonically identifies its ideal with the kernel of a
residue evaluation. Away from the conductor, multiply by the conductor to extend each
evaluation to the maximal order. At a conductor prime its nonconstant part is nilpotent
modulo the prime, and the unique kernel is a scalar multiple of the next larger order.
-/

namespace MetaMathlibExt
open NumberField Ideal Module UniqueFactorizationMonoid
open scoped nonZeroDivisors
noncomputable section

-- `ℤ + f𝒪_K` as a subring of `𝒪_K`; `conductorOrder_eq` identifies it with
-- `NumberField.orderOfConductor K f` pulled back to `𝒪_K`.
private def conductorOrder (K : Type*) [Field K] (f : ℕ) :
    Subring (integralClosure ℤ K) where
  carrier := {x | ∃ z : ℤ, ∃ y, x=z+(f:integralClosure ℤ K)*y}
  one_mem' := ⟨1,0,by simp⟩
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by rintro _ _ ⟨z,y,rfl⟩ ⟨w,v,rfl⟩; exact ⟨z+w,y+v,by push_cast; ring⟩
  neg_mem' := by rintro _ ⟨z,y,rfl⟩; exact ⟨-z,-y,by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨z,y,rfl⟩ ⟨w,v,rfl⟩
    exact ⟨z*w,z*v+w*y+f*y*v,by push_cast; ring⟩

private abbrev S (K : Type*) [Field K] := integralClosure ℤ K
private abbrev O (K : Type*) [Field K] := conductorOrder K

private lemma conductorOrder_eq (K : Type*) [Field K] [NumberField K] (f : ℕ) :
    conductorOrder K f =
      ((NumberField.orderOfConductor K f).comap (integralClosure ℤ K).val).toSubring := by
  ext x
  change (∃ z : ℤ, ∃ y, x=z+(f:integralClosure ℤ K)*y) ↔
    (x : K) ∈ NumberField.orderOfConductor K f
  rw [NumberField.mem_orderOfConductor]
  constructor
  · rintro ⟨z,y,rfl⟩; exact ⟨z,y,y.2,by simp⟩
  · rintro ⟨z,y,hy,e⟩; exact ⟨z,⟨y,hy⟩,Subtype.ext (by simpa using e)⟩
private abbrev idx {R : Type*} [CommRing R] (I : Ideal R) := Nat.card (R ⧸ I)
private abbrev indexP (R : Type*) [CommRing R] (p : ℕ) := {I : Ideal R // idx I = p}

private def residueEquiv (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime) :
    (R →+* ZMod p) ≃ indexP R p := by
  classical
  let F (g : R →+* ZMod p) : indexP R p := ⟨RingHom.ker g,by
    have sur : Function.Surjective g := by
      intro x; obtain ⟨z,hz⟩ := ZMod.intCast_surjective x; exact ⟨z,by simpa using hz⟩
    rw [idx,Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv,Nat.card_zmod]⟩
  apply Equiv.ofBijective F; constructor
  · intro g h eq; have E := congrArg Subtype.val eq
    ext x; obtain ⟨z,hz⟩ := ZMod.intCast_surjective (g x)
    have m : x-(z:R)∈RingHom.ker g := by simp [RingHom.mem_ker,hz]
    change RingHom.ker g=RingHom.ker h at E; rw [E,RingHom.mem_ker,map_sub,map_intCast] at m
    exact hz.symm.trans (sub_eq_zero.mp m).symm
  · rintro ⟨I,hI⟩
    let finiteQ : Finite (R⧸I) := Nat.finite_of_card_ne_zero (hI.trans_ne hp.ne_zero)
    let ftypeQ := Fintype.ofFinite (R⧸I)
    let e := ZMod.ringEquivOfPrime (R⧸I) hp (by simpa only [←Nat.card_eq_fintype_card] using hI)
    refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk I),Subtype.ext ?_⟩
    ext x; change e.symm (Ideal.Quotient.mk I x)=0 ↔ x∈I
    rw [←map_zero e.symm,e.symm.injective.eq_iff,Ideal.Quotient.eq_zero_iff_mem]

variable {K : Type*} [Field K] [NumberField K]
private def scaled (f : ℕ) (x : S K) : O K f := ⟨f*x,0,x,by simp⟩
omit [NumberField K] in
private lemma scaled_mul (f : ℕ) (x y : S K) :
    scaled f x * scaled f y = (f:O K f) * scaled f (x*y) := by
  apply Subtype.ext; dsimp [scaled]; ring
omit [NumberField K] in
private lemma scaled_coe (f : ℕ) (x : O K f) : scaled f (x:S K)=(f:O K f)*x := rfl
private def restriction {p f : ℕ} (hp : p.Prime) (good : ¬ p ∣ f) :
    (S K →+* ZMod p) ≃ (O K f →+* ZMod p) := by
  let primeFact : Fact p.Prime := ⟨hp⟩
  have fn : (f:ZMod p)≠0 := fun h ↦ good ((ZMod.natCast_eq_zero_iff ..).mp h)
  let extend (g : O K f →+* ZMod p) : S K →+* ZMod p :=
    { toFun := fun x ↦ g (scaled f x)/(f:ZMod p)
      map_zero' := by
        rw [show scaled f (0:S K)=0 by apply Subtype.ext; simp [scaled],map_zero,zero_div]
      map_one' := by
        rw [show scaled f (1:S K)=(f:O K f) by apply Subtype.ext; simp [scaled],
          map_natCast,div_self fn]
      map_add' := fun x y ↦ by
        change g (scaled f (x+y)) / _ = g (scaled f x) / _ + g (scaled f y) / _
        rw [show scaled f (x+y)=scaled f x+scaled f y by
          apply Subtype.ext; dsimp [scaled]; ring]
        exact (congrArg (fun u : ZMod p ↦ u/(f:ZMod p))
          (g.map_add' (scaled f x) (scaled f y))).trans
          (add_div ..)
      map_mul' := fun x y ↦ by
        have h := congrArg g (scaled_mul f x y); rw [map_mul,map_mul,map_natCast] at h
        field_simp; linear_combination -h }
  refine ⟨fun g ↦ g.comp (O K f).subtype,extend,?_,?_⟩
  · intro g; ext x; change g ((f:S K)*x)/(f:ZMod p)=g x; rw [map_mul,map_natCast]; field_simp
  · intro g; ext x; change g (scaled f (x:S K))/(f:ZMod p)=g x
    rw [scaled_coe,map_mul,map_natCast]; field_simp

/-- The ambient field elements carrying the given integral ideal into itself by multiplication. -/
public def cmIdealMultiplier {K : Type*} [Field K] {R : Subring (integralClosure ℤ K)}
    (I : Ideal R) : Set K := {x | ∀ i : I, ∃ j : I,
      x * (((i : R) : integralClosure ℤ K) : K) = (((j : R) : integralClosure ℤ K) : K)}
private def carrierK (f : ℕ) : Set K := (fun y : S K ↦ (y:K)) '' (O K f : Set (S K))
private lemma proper_good {p f : ℕ} (hp : p.Prime) (good : ¬ p ∣ f) (I : indexP (O K f) p) :
    cmIdealMultiplier I.1 = carrierK f := by
  let g := (residueEquiv (O K f) hp).symm I
  have eq : RingHom.ker g=I.1 := congrArg Subtype.val ((residueEquiv (O K f) hp).apply_symm_apply I)
  have memp : (p:O K f)∈I.1 := by rw [←eq,RingHom.mem_ker,map_natCast,ZMod.natCast_self]
  ext x; constructor
  · intro h
    have powers (n : ℕ) : ∃ i : I.1, (((i:O K f):S K):K)=(p:K)*x^n := by
      induction n with
      | zero => exact ⟨⟨p,memp⟩,by simp⟩
      | succ n ih => obtain ⟨i,hi⟩ := ih; obtain ⟨j,hj⟩ := h i; exact ⟨j,by rw [←hj,hi]; ring⟩
    have almost : IsAlmostIntegral (S K) x := by
      refine ⟨p,mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hp.ne_zero),fun n ↦ ?_⟩
      obtain ⟨i,hi⟩ := powers n; exact ⟨((i:O K f):S K),hi⟩
    obtain ⟨z,hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R:=S K)).mp almost.isIntegral
    change (z:K)=x at hz
    have pz : (p:S K)*z ∈ O K f := by
      obtain ⟨i,hi⟩ := powers 1
      convert (i:O K f).prop using 1; apply Subtype.ext
      change (p:K)*(z:K)=_; simpa [hz] using hi.symm
    have bez := Nat.Coprime.isCoprime (hp.coprime_iff_not_dvd.mpr good)
    obtain ⟨a,b,ab⟩ : IsCoprime (p:ℤ) (f:ℤ) := bez
    refine ⟨z,?_,hz⟩
    have m := (O K f).add_mem (intCast_mem (O K f) a |> fun ha ↦ (O K f).mul_mem ha pz)
      ((O K f).mul_mem (intCast_mem (O K f) b) (scaled f z).prop)
    have e : (a:S K)*p+b*f=1 := by exact_mod_cast ab
    have Z : z=(a:S K)*(p*z)+b*(f*z) := by linear_combination -z*e
    exact Z.symm ▸ m
  · rintro ⟨z,hz,rfl⟩ i; exact ⟨⟨⟨z,hz⟩*i.1,I.1.mul_mem_left _ i.2⟩,rfl⟩

private lemma maxCount {p : ℕ} (hp : p.Prime) (rank : finrank ℚ K = 2) :
    (Nat.card (indexP (S K) p) : ℤ) = 1 + NumberField.quadraticSplittingSign K p := by
  classical
  let infiniteS : Infinite (S K) := Infinite.of_injective (Int.cast : ℤ → S K) Int.cast_injective
  let fs := normalizedFactors (Ideal.span {(p:S K)})
  let primes := fs.toFinset.filter (fun P ↦ Ideal.absNorm P=p)
  have mem (P : Ideal (S K)) : P∈primes ↔ idx P=p := by
    simp only [primes,Finset.mem_filter,Multiset.mem_toFinset]
    rw [Ideal.absNorm_eq_natCard]; change _ ∧ idx P=p ↔ idx P=p
    refine ⟨And.right,fun norm ↦ ⟨?_,norm⟩⟩
    obtain ⟨g,hg⟩ := (residueEquiv (S K) hp).surjective ⟨P,norm⟩
    have eq : RingHom.ker g=P := congrArg Subtype.val hg
    have primeFact : Fact p.Prime := ⟨hp⟩
    have pp : P.IsPrime := eq ▸ RingHom.ker_isPrime g
    have h0 : P ≠ ⊥ := by
      intro e; have h : (p:S K)∈P := by rw [←eq,RingHom.mem_ker,map_natCast,ZMod.natCast_self]
      rw [e,Ideal.mem_bot] at h; exact hp.ne_zero (by exact_mod_cast h)
    have pmem : (p:S K)∈P := by rw [←eq]; change g (p:S K)=0; rw [map_natCast,ZMod.natCast_self]
    have dvd : P ∣ Ideal.span {(p:S K)} :=
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr pmem))
    apply (Ideal.mem_normalizedFactors_iff (by simpa using hp.ne_zero : Ideal.span {(p:S K)}≠⊥)).mpr
    exact ⟨pp,Ideal.dvd_iff_le.mp dvd⟩
  have card : Nat.card (indexP (S K) p)=primes.card := by
    rw [←Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun P ↦ (mem P).symm)
  rw [card]; unfold NumberField.quadraticSplittingSign
  rcases NumberField.normalizedFactors_span_natCast_of_finrank_eq_two rank hp with
    ⟨P,Q,ne,F,np,nq⟩|⟨P,F,np⟩|⟨P,F,np⟩
  · simp [primes,fs,F,Finset.filter_insert,Finset.filter_singleton,np,nq,ne]
  · have h : p^2≠p := by nlinarith [hp.two_le]
    simp [primes,fs,F,np,h]
  · simp [primes,fs,F,Finset.filter_singleton,np]

private lemma badCase {p g : ℕ} (hp : p.Prime) (gp : 0 < g) (basis : Basis (Fin 2) ℤ (S K))
    (first : basis 0 = 1) : let f := p * g
      ∃ I : indexP (O K f) p, (∀ J : indexP (O K f) p, J=I) ∧
        (∀ z : S K, (∃ i : I.1, ((i : O K f) : S K) = z) ↔ ∃ y ∈ O K g, z = p*y) ∧
        cmIdealMultiplier I.1 = carrierK g ∧ carrierK (K := K) g ≠ carrierK (K := K) f := by
  classical
  let primeFact : Fact p.Prime := ⟨hp⟩
  let f := p*g
  let c (x : S K) := basis.repr x 0
  have c0 (z : ℤ) : c (z:S K)=z := by
    change basis.repr (z:S K) 0=z
    rw [←zsmul_one,←first,map_zsmul]; simp only [Finsupp.smul_apply,basis.repr_self,
      Finsupp.single_eq_same,smul_eq_mul,mul_one]
  have val (z : ℤ) (y : S K) : (c (z+(f:S K)*y):ZMod p)=z := by
    rw [show (z+(f:S K)*y)=(z:S K)+f • y by simp [nsmul_eq_mul]]
    change ((basis.repr ((z:S K)+f • y) 0:ℤ):ZMod p)=_
    rw [map_add,map_nsmul]; change ((c (z:S K)+(f:ℤ)*c y:ℤ):ZMod p)=_
    rw [c0]; push_cast; simp [f]
  let ev : O K f →+* ZMod p :=
    { toFun := fun x ↦ c x.1
      map_one' := by change (c (1:S K):ZMod p)=1; simpa using congrArg (Int.cast : ℤ→ZMod p) (c0 1)
      map_zero' := by change (c (0:S K):ZMod p)=0; simp [c]
      map_add' := fun x y ↦ by change (basis.repr (x.1+y.1) 0:ZMod p)=_; simp [c]
      map_mul' := by
        rintro ⟨_,⟨z,y,rfl⟩⟩ ⟨_,⟨w,v,rfl⟩⟩
        change (c ((z+f*y)*(w+f*v)):ZMod p)=_
        rw [show ((z:S K)+f*y)*(w+f*v)=(z*w:ℤ)+f*(z*v+w*y+f*y*v) by push_cast; ring,val]
        simp only [val,Int.cast_mul] }
  let I := residueEquiv (O K f) hp ev
  have eqI : I.1=RingHom.ker ev := rfl
  have form (x : O K f) (y : S K) (z : ℤ) (e : x.1=z+f*y) : ev x=z := by
    change (c x.1:ZMod p)=_; rw [e,val]
  have unique (h : O K f →+* ZMod p) : h=ev := by
    ext x; obtain ⟨z,y,e⟩ := x.prop
    have sq : (h (scaled f y))^2=0 := by rw [sq,←map_mul,scaled_mul,map_mul,map_natCast]; simp [f]
    have zero := sq_eq_zero_iff.mp sq
    have X : x=(z:O K f)+scaled f y := Subtype.ext e
    rw [form x y z e,X]
    exact (h.map_add' _ _).trans (by
      change h (z:O K f)+h (scaled f y)=(z:ZMod p); rw [map_intCast,zero,add_zero])
  have rangeI (z : S K) : (∃ i : I.1, ((i:O K f):S K)=z) ↔ ∃ y ∈ O K g, z=p*y := by
    constructor
    · rintro ⟨i,rfl⟩; obtain ⟨w,y,e⟩ := i.1.prop
      have h : (w:ZMod p)=0 := (form i.1 y w e).symm.trans i.2
      obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
      refine ⟨v+g*y,⟨v,y,rfl⟩,?_⟩; rw [e,hv]; dsimp [f]; push_cast; ring
    · rintro ⟨_,⟨w,y,rfl⟩,rfl⟩
      let v : O K f := ⟨(p:S K)*(w+g*y),⟨(p:ℤ)*w,y,by dsimp [f]; push_cast; ring⟩⟩
      have evv : ev v=((p:ℤ)*w:ℤ) := form v y _ (by dsimp [v,f]; push_cast; ring)
      exact ⟨⟨v,by change ev v=0; simp [evv]⟩,rfl⟩
  refine ⟨I,fun J ↦ ?_,rangeI,?_,?_⟩
  · obtain ⟨h,rfl⟩ := (residueEquiv (O K f) hp).surjective J; rw [unique h]
  · ext x; constructor
    · intro h; obtain ⟨v,hv⟩ := (rangeI (p:S K)).mpr ⟨1,(O K g).one_mem,by simp⟩
      obtain ⟨j,hj⟩ := h v; obtain ⟨w,hw,e⟩ := (rangeI j.1.1).mp ⟨j,rfl⟩
      refine ⟨w,hw,?_⟩; rw [hv,e] at hj
      apply mul_right_cancel₀ (show (p:K)≠0 by exact_mod_cast hp.ne_zero)
      simpa [mul_comm] using hj.symm
    · rintro ⟨y,hy,rfl⟩ i; obtain ⟨w,hw,e⟩ := (rangeI i.1.1).mp ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := (rangeI ((p:S K)*(y*w))).mpr ⟨y*w,(O K g).mul_mem hy hw,rfl⟩
      exact ⟨j,by rw [hj,e]; push_cast; ring⟩
  · intro E; have H : ((g:S K)*basis 1:K)∈carrierK g := ⟨_,(scaled g (basis 1)).prop,rfl⟩
    rw [E] at H; obtain ⟨z,⟨w,y,e⟩,hz⟩ := H
    have eq : (g:S K)*basis 1=(w:S K)+f*y := (Subtype.ext hz).symm.trans e
    have lin : (g:ℤ) • basis 1 = w • basis 0 + (f:ℤ) • y := by
      simpa [zsmul_eq_mul,first] using eq
    have v := congrArg (fun t : S K ↦ basis.repr t 1) lin
    change basis.repr ((g:ℤ) • basis 1) 1=basis.repr (w • basis 0+(f:ℤ) • y) 1 at v
    rw [map_zsmul,map_add,map_zsmul,map_zsmul] at v
    have vv : (g:ℤ)=((p:ℤ)*g)*basis.repr y 1 := by simpa [f] using v
    have dv : (p:ℤ)∣1 := ⟨basis.repr y 1,by
      apply mul_left_cancel₀ (show (g:ℤ)≠0 by exact_mod_cast gp.ne')
      linear_combination vv⟩
    exact hp.not_dvd_one (by exact_mod_cast dv)

private theorem main_aux
    (K : Type*) [Field K] [NumberField K] (rank : Module.finrank ℚ K = 2)
    (basis : Basis (Fin 2) ℤ (integralClosure ℤ K)) (first : basis 0 = 1)
    {f p : ℕ} (hf : 0 < f) (hp : p.Prime) :
    let S := integralClosure ℤ K
    let R := conductorOrder K f
    let ideals := {I : Ideal R // Nat.card (R ⧸ I) = p}
    (¬p ∣ f → (∃ e : {J : Ideal S // Nat.card (S ⧸ J) = p} ≃ ideals,
      ∀ J, (e J).1 = Ideal.comap R.subtype J.1 ∧ Ideal.map R.subtype (e J).1 = J.1) ∧
      (Nat.card ideals : ℤ) = 1 + NumberField.quadraticSplittingSign K p ∧
      ∀ I : ideals, cmIdealMultiplier I.1 = (fun z : S ↦ (z : K)) '' (R : Set S)) ∧
    (p ∣ f → ∃ I : ideals, (∀ J : ideals, J = I) ∧
      (∀ x : S, (∃ i : I.1, ((i : R) : S) = x) ↔
        ∃ y ∈ conductorOrder K (f/p), x = (p : S) * y) ∧
      cmIdealMultiplier I.1 = (fun z : S ↦ (z : K)) '' (conductorOrder K (f/p) : Set S) ∧
      cmIdealMultiplier I.1 ≠ (fun z : S ↦ (z : K)) '' (R : Set S)) := by
  dsimp only; constructor
  · intro good
    let e := ((residueEquiv (S K) hp).symm.trans (restriction (K:=K) hp good)).trans
      (residueEquiv (O K f) hp)
    refine ⟨⟨e,?_⟩,(by rw [←Nat.card_congr e]; exact maxCount hp rank),proper_good hp good⟩
    intro J
    have con : (e J).1 = Ideal.comap (O K f).subtype J.1 := by
      obtain ⟨h,rfl⟩ := (residueEquiv (S K) hp).surjective J; simp [e]; rfl
    refine ⟨con,?_⟩; rw [con]; apply le_antisymm Ideal.map_comap_le
    intro x hx; let H := Ideal.map (O K f).subtype (Ideal.comap (O K f).subtype J.1)
    obtain ⟨h,eh⟩ := (residueEquiv (S K) hp).surjective J
    have pJ : (p:S K)∈J.1 := by rw [←eh]; change h (p:S K)=0; simp
    have pH : (p:S K)∈H := Ideal.mem_map_of_mem _
      (show (p:O K f)∈Ideal.comap (O K f).subtype J.1 from pJ)
    have fx : (f:S K)*x∈H :=
      Ideal.mem_map_of_mem _
        (show scaled f x∈Ideal.comap (O K f).subtype J.1 from J.1.mul_mem_left _ hx)
    obtain ⟨a,b,eq⟩ := (hp.coprime_iff_not_dvd.mpr good).isCoprime
    have br : (a:S K)*p+b*f=1 := by exact_mod_cast eq
    have both := H.add_mem (H.mul_mem_left ((a:S K)*x) pH) (H.mul_mem_left (b:S K) fx)
    have id : (a:S K)*x*p+b*(f*x)=x := by linear_combination x*br
    exact id ▸ both
  · rintro ⟨g,rfl⟩
    obtain ⟨I,hu,rangeI,hM,hn⟩ := badCase hp (show 0<g by by_contra! h; simp_all) basis first
    refine ⟨I,hu,?_,?_,?_⟩
    · rw [Nat.mul_div_cancel_left _ hp.pos]; exact rangeI
    · change cmIdealMultiplier I.1 = carrierK (p*g/p)
      rw [Nat.mul_div_cancel_left _ hp.pos]; exact hM
    · rw [hM]; exact hn


/-- **Proper prime-norm ideals in a quadratic order, and the multiplier at a conductor prime.**
Let $K$ be a quadratic field, let $\mathcal O_K$ have an integral basis whose first element is
$1$, let $f>0$ and let $\mathcal O_f=\mathbb Z+f\mathcal O_K$ be the order of conductor $f$
(`NumberField.orderOfConductor K f`, viewed inside $\mathcal O_K$). Let $p$ be prime, and
consider the ideals of $\mathcal O_f$ of index $p$.
* If $p\nmid f$, contraction from $\mathcal O_K$ is a bijection from the ideals of
  $\mathcal O_K$ of index $p$ onto them, with extension as inverse. Their number is
  $1+\chi_K(p)$, where $\chi_K(p)$ is `NumberField.quadraticSplittingSign K p`, and the
  multiplier ring of each of them is $\mathcal O_f$.
* If $p\mid f$, there is exactly one such ideal, namely $p\mathcal O_{f/p}$, and its multiplier
  ring is $\mathcal O_{f/p}\ne\mathcal O_f$.
The result holds for real as well as imaginary quadratic fields.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 22,
Lemma 22.6 and Corollary 22.7, pp. 5–6, <https://math.mit.edu/classes/18.783/2019/LectureNotes22.pdf#page=5>,
treats imaginary quadratic orders; its inert, ramified and split counts give the sign $+$ in
$1+\chi_K(p)$. The real quadratic case and the multiplier identification are derived here. The
splitting of $p$ in $\mathcal O_K$ is taken as known. -/
public theorem quadratic_order_proper_prime_norm_ideals_and_conductor_multiplier
    (K : Type*) [Field K] [NumberField K] (rank : Module.finrank ℚ K = 2)
    (basis : Basis (Fin 2) ℤ (integralClosure ℤ K)) (first : basis 0 = 1)
    {f p : ℕ} (hf : 0 < f) (hp : p.Prime) :
    let S := integralClosure ℤ K
    let R := ((NumberField.orderOfConductor K f).comap (integralClosure ℤ K).val).toSubring
    let R' := ((NumberField.orderOfConductor K (f/p)).comap (integralClosure ℤ K).val).toSubring
    let ideals := {I : Ideal R // Nat.card (R ⧸ I) = p}
    (¬p ∣ f → (∃ e : {J : Ideal S // Nat.card (S ⧸ J) = p} ≃ ideals,
      ∀ J, (e J).1 = Ideal.comap R.subtype J.1 ∧ Ideal.map R.subtype (e J).1 = J.1) ∧
      (Nat.card ideals : ℤ) = 1 + NumberField.quadraticSplittingSign K p ∧
      ∀ I : ideals, cmIdealMultiplier I.1 = (fun z : S ↦ (z : K)) '' (R : Set S)) ∧
    (p ∣ f → ∃ I : ideals, (∀ J : ideals, J = I) ∧
      (∀ x : S, (∃ i : I.1, ((i : R) : S) = x) ↔
        ∃ y ∈ R', x = (p : S) * y) ∧
      cmIdealMultiplier I.1 = (fun z : S ↦ (z : K)) '' (R' : Set S) ∧
      cmIdealMultiplier I.1 ≠ (fun z : S ↦ (z : K)) '' (R : Set S)) := by
  dsimp only
  rw [← conductorOrder_eq K f, ← conductorOrder_eq K (f/p)]
  exact main_aux K rank basis first hf hp

end
end MetaMathlibExt
