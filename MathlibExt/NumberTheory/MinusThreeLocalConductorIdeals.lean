/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open IsLocalRing
private abbrev twoP : Ideal ℤ := Ideal.span {(2:ℤ)}
private instance eisTwoPrime : twoP.IsPrime :=
  (Ideal.span_singleton_prime (by decide)).mpr (by norm_num)
private abbrev D := Localization.AtPrime twoP
private noncomputable abbrev B := QuadraticAlgebra D (-1) (-1)
private instance eisTwoDvr : IsDiscreteValuationRing D :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (show twoP≠⊥ by simp [twoP]) D
private lemma uni : IsLocalRing.maximalIdeal D = Ideal.span {(2:D)} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]; simp [twoP,Ideal.map_span]
private lemma piIrr : Irreducible (2:D) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr uni
private noncomputable def ρ : D →+* ZMod 2 := IsLocalization.lift (M := twoP.primeCompl)
  (S := D) (g := Int.castRingHom (ZMod 2)) (fun x => by
    apply isUnit_iff_ne_zero.mpr; intro h; apply x.2
    apply Ideal.mem_span_singleton.mpr; exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
private lemma rzero (x : D) : ρ x=0 ↔ (2:D)∣x := by
  constructor
  · intro h; apply Ideal.mem_span_singleton.mp; rw [← uni,mem_maximalIdeal]
    intro u; exact (u.map ρ).ne_zero h
  · rintro ⟨a,rfl⟩; rw [map_mul,map_ofNat, show (2:ZMod 2)=0 by decide,zero_mul]
private noncomputable abbrev O : Subring B where
  carrier := {x | ρ x.im=0}
  zero_mem' := by simp
  one_mem' := map_zero _
  add_mem' := by intro x y hx hy; change ρ (x.im+y.im)=0; rw [map_add,hx,hy,add_zero]
  neg_mem' := by intro x hx; change ρ (-x.im)=0; rw [map_neg,hx,neg_zero]
  mul_mem' := by
    intro x y hx hy; change ρ x.im=0 at hx; change ρ y.im=0 at hy
    change ρ (x.re*y.im+x.im*y.re+(-1)*x.im*y.im)=0
    simp only [map_add,map_mul,hx,hy,mul_zero,zero_mul,add_zero]
private noncomputable abbrev w : B := QuadraticAlgebra.omega
private noncomputable abbrev δ (b : B) := (ρ b.re,ρ b.im)
private lemma normUnit (b : B) : IsUnit b ↔ δ b ≠ (0,0) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, ← notMem_maximalIdeal, uni,
      Ideal.mem_span_singleton, ←rzero]
  change _ ↔ (ρ b.re,ρ b.im)≠(0,0)
  rw [QuadraticAlgebra.norm_def]; simp only [map_add,map_sub,map_mul,map_neg,map_one]
  generalize ρ b.re=a; generalize ρ b.im=c; fin_cases a <;> fin_cases c <;> decide
private lemma scaleRe (k : ℕ) (z : B) : (((2:B)^k*z).re,((2:B)^k*z).im)=
    ((2:D)^k*z.re,(2:D)^k*z.im) := by
  have h : (2:B)^k=algebraMap D B ((2:D)^k) := by rw [map_pow,map_ofNat]
  rw [h,← Algebra.smul_def]; rfl
private lemma twoDvd (b : B) : (2:B) ∣ b ↔ (2:D) ∣ b.re ∧ (2:D) ∣ b.im := by
  have sc (z : B) : (((2:B)*z).re, ((2:B)*z).im)=(2*z.re, 2*z.im) := by
    simpa only [pow_one] using scaleRe 1 z
  constructor
  · rintro ⟨a,rfl⟩; exact ⟨⟨_,congrArg Prod.fst (sc a)⟩,⟨_,congrArg Prod.snd (sc a)⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨⟨x, y⟩, QuadraticAlgebra.ext (hx.trans (congrArg Prod.fst (sc ⟨x, y⟩)).symm)
        (hy.trans (congrArg Prod.snd (sc ⟨x, y⟩)).symm)⟩
private lemma cancelTwo (k : ℕ) : Function.Injective (fun z : B => (2:B)^k*z) := by
  intro z y h; have e := congrArg (fun a : B => (a.re,a.im)) h
  rw [scaleRe,scaleRe] at e
  exact QuadraticAlgebra.ext (mul_left_cancel₀ (pow_ne_zero _ piIrr.ne_zero) (congrArg Prod.fst e))
    (mul_left_cancel₀ (pow_ne_zero _ piIrr.ne_zero) (congrArg Prod.snd e))
-- A nonzero pair has finite simultaneous divisibility by two. After the last division,
-- its reduction is nonzero in the four-element residue field and its norm is a unit.
private lemma powerUnit (z : B) (hz : z ≠ 0) : ∃ k : ℕ, ∃ u : Bˣ, z = (2 : B) ^ k * u := by
  have bound (c : D) (hc : c≠0) : ∃ n : ℕ, ¬(2:D)^n ∣ c := by
    obtain ⟨m,u,eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc piIrr
    refine ⟨m+1,?_⟩; rw [eq,IsUnit.dvd_mul_left u.isUnit,pow_succ]; intro e
    exact piIrr.not_isUnit (isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left (pow_ne_zero m
        piIrr.ne_zero)).mp (by simpa only [mul_one] using e)))
  have ex : ∃ n : ℕ, ¬(2:B)^n ∣ z := by
    have get {n : ℕ} (h : (2:B)^n∣z) : (2:D)^n∣z.re ∧ (2:D)^n∣z.im := by
      obtain ⟨a, rfl⟩ := h
      exact ⟨⟨_, congrArg Prod.fst (scaleRe n a)⟩, ⟨_, congrArg Prod.snd (scaleRe n a)⟩⟩
    by_cases r : z.re=0
    · obtain ⟨n,h⟩ := bound z.im (fun e => hz (QuadraticAlgebra.ext r e))
      exact ⟨n,fun d => h (get d).2⟩
    · obtain ⟨n,h⟩ := bound z.re r; exact ⟨n,fun d => h (get d).1⟩
  classical
  let n := Nat.find ex
  have no := Nat.find_spec ex
  have pos : 0<n := by
    by_contra! h; apply no; change (2:B)^n ∣ z; rw [show n=0 by omega,pow_zero]; exact one_dvd _
  obtain ⟨a,h⟩ := not_not.mp (Nat.find_min ex (show n-1<n by omega))
  have unit : IsUnit a := by
    apply normUnit a |>.mpr; intro eq; obtain ⟨v,hv⟩ := (twoDvd a).mpr
      ⟨(rzero _).mp (congrArg Prod.fst eq),(rzero _).mp (congrArg Prod.snd eq)⟩
    apply no; refine ⟨v,?_⟩; change z=(2:B)^n*v
    calc z = 2^(n-1)*(2*v) := h.trans (congrArg _ hv)
         _ = _ := by rw [← mul_assoc,←pow_succ,Nat.sub_add_cancel pos]
  exact ⟨n-1,unit.unit,h⟩

private noncomputable abbrev E := QuadraticAlgebra (ZMod 2) (ρ (-1)) (ρ (-1))
private noncomputable abbrev barE : B →+* E := QuadraticAlgebra.mapRingHom ρ _ _
private noncomputable abbrev μ (b : B) : B →+ B := AddMonoidHom.mulLeft b
private noncomputable def bk (k : ℕ) : AddSubgroup B := (μ ((2:B)^k)).range
private noncomputable def line (k : ℕ) (u : Bˣ) := O.toAddSubgroup.map (μ ((2:B)^k*(u:B)))
private noncomputable def downstairs (I : Ideal O) := I.toAddSubgroup.map O.subtype.toAddMonoidHom
private lemma residue (x : B) : x∈O ↔ barE x=0 ∨ barE x=1 := by
  change ρ x.im=0 ↔ _
  constructor
  · intro h; have alt : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
    rcases alt (ρ x.re) with e|e
    · exact Or.inl (QuadraticAlgebra.ext e h)
    · exact Or.inr (QuadraticAlgebra.ext e h)
  · rintro (h|h) <;> exact congrArg QuadraticAlgebra.im h
private lemma mulLine (k : ℕ) (u : Bˣ) (x : B) : (2:B)^k*x ∈ line k u ↔
    barE x=0 ∨ barE x=barE (u:B) := by
  constructor
  · rintro ⟨r,hr,eq⟩; change (2:B)^k*u*r=2^k*x at eq
    rw [mul_assoc] at eq; rw [← cancelTwo k eq,map_mul]
    rcases (residue r).mp hr with hr|hr <;> simp [hr]
  · intro h; refine ⟨(↑u⁻¹:B)*x,(residue _).mpr ?_,?_⟩
    · rw [map_mul]; rcases h with h|h
      · simp [h]
      · right; rw [h,← map_mul,Units.inv_mul,map_one]
    · change (2:B)^k*u*((↑u⁻¹:B)*x)=2^k*x; simp [mul_assoc]
private lemma wCube : w^3=1 := by
  ext <;> norm_num [w, pow_succ, QuadraticAlgebra.omega, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul]
private noncomputable abbrev W : Bˣ :=
  ((isUnit_pow_iff (by decide : 3≠0)).mp (wCube ▸ isUnit_one)).unit
private lemma residues (u : Bˣ) : ∃! j : Fin 3, barE (u:B)=barE ((W^j.val:Bˣ):B) := by
  have hu := (normUnit (u:B)).mp u.isUnit
  let f (j : Fin 3) : ZMod 2 × ZMod 2 := if j=0 then (1,0) else if j=1 then (0,1) else (1,1)
  have row (j : Fin 3) : δ ((W^j.val:Bˣ):B) = f j := by
    fin_cases j <;> apply Prod.ext <;> norm_num [f,δ,W,w,QuadraticAlgebra.omega,pow_succ,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_ofNat] <;> first
      | exact map_one ρ
      | exact map_zero ρ
  have finite : ∀ a : ZMod 2 × ZMod 2, a≠0 → ∃! j : Fin 3, a=f j  := by
    intro ⟨a,b⟩ hn; fin_cases a <;> fin_cases b <;> first
      | exact (hn rfl).elim
      | (refine ⟨0,rfl,?_⟩; decide)
      | (refine ⟨1,rfl,?_⟩; decide)
      | (refine ⟨2,rfl,?_⟩; decide)
  obtain ⟨j,hj,uniq⟩ := finite (δ (u:B)) hu
  have iff (j : Fin 3) : barE (u:B)=barE ((W^j.val:Bˣ):B) ↔ δ (u:B)=f j := by
    rw [← row]; exact ⟨fun e => congrArg (fun b : E => (b.re,b.im)) e,
      fun e => QuadraticAlgebra.ext (congrArg Prod.fst e) (congrArg Prod.snd e)⟩
  exact ⟨j,(iff j).mpr hj,fun i h => uniq i ((iff i).mp h)⟩
private lemma lineIncl (k : ℕ) (u : Bˣ) : line k u ≤ bk k := by
  rintro _ ⟨r,_,rfl⟩; exact ⟨(u:B)*r,(mul_assoc _ _ _).symm⟩
private lemma levelIndex (k : ℕ) : (bk k).index = 4^k := by
  let proj : B →+ ZMod 2 × ZMod 2 :=
    { toFun := δ, map_zero' := by simp [δ], map_add' := fun x y => by ext <;> simp [δ] }
  have sur : Function.Surjective ρ := fun a => ⟨(a.val:D), by rw [map_natCast,
      ZMod.natCast_zmod_val]⟩
  have all : Function.Surjective proj := fun ⟨a,b⟩ => by
    obtain ⟨x,hx⟩ := sur a; obtain ⟨y,hy⟩ := sur b; exact ⟨⟨x,y⟩,Prod.ext hx hy⟩
  have ker : proj.ker = bk 1 := by
    ext z; change (ρ z.re,ρ z.im)=(0,0) ↔ ∃ a : B, (2:B)^1*a=z
    rw [pow_one,Prod.mk.injEq,rzero,rzero,←twoDvd]; exact exists_congr (fun _ => eq_comm)
  have idx : (bk 1).index=4 := by
    rw [← ker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr all,
        AddSubgroup.card_top, Nat.card_prod]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  induction k with
  | zero => have eq : bk 0=⊤ := by ext z; simp [bk,μ]
            simp [eq]
  | succ k ih =>
    have e : bk (k+1) = (bk k).map (μ 2) := by
      ext z; constructor
      · rintro ⟨r,hr⟩; exact ⟨2^k*r,⟨r,rfl⟩,by simpa [μ,pow_succ',mul_assoc] using hr⟩
      · rintro ⟨_,⟨r,rfl⟩,rfl⟩; exact ⟨r,by simp [μ,pow_succ',mul_assoc]⟩
    have inj : Function.Injective (μ 2) := by simpa [μ] using cancelTwo 1
    rw [e,AddSubgroup.index_map_of_injective _ inj,ih,pow_succ]; congr 1
    simpa only [bk,pow_one] using idx
private lemma baseIndex : O.toAddSubgroup.index=2 := by
  let proj : B →+ ZMod 2 :=
    { toFun := fun z => ρ z.im, map_zero' := map_zero _, map_add' := fun x y => map_add .. }
  have ker : proj.ker=O.toAddSubgroup := rfl
  have sur : Function.Surjective proj := fun a => ⟨⟨0,(a.val:D)⟩,by
    change ρ (a.val:D)=a; rw [map_natCast,ZMod.natCast_zmod_val]⟩
  rw [← ker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr sur, AddSubgroup.card_top]
  simp [Nat.card_eq_fintype_card, ZMod.card]
private lemma lineIndex (k : ℕ) (u : Bˣ) : (line k u).index=2*4^k := by
  have inj : Function.Injective (μ ((2:B)^k*(u:B))) := by
    intro a b h; exact u.isUnit.mul_left_cancel (cancelTwo k (by simpa [μ,mul_assoc] using h))
  have range : (μ ((2:B)^k*(u:B))).range=bk k := by
    ext z; constructor
    · rintro ⟨r,rfl⟩; exact ⟨u*r,(mul_assoc _ _ _).symm⟩
    · rintro ⟨r,rfl⟩
      refine ⟨(↑u⁻¹:B)*r,?_⟩
      change (2:B)^k*u*((↑u⁻¹:B)*r)=2^k*r; simp [mul_assoc]
  rw [line,AddSubgroup.index_map_of_injective _ inj,baseIndex,range,levelIndex]

private lemma sameLine (k : ℕ) {u v : Bˣ} : line k u=line k v ↔ barE (u:B)=barE (v:B) := by
  constructor
  · intro e; have h : 2^k*(u:B) ∈ line k v := e ▸ (mulLine k u _).mpr (Or.inr rfl)
    exact ((mulLine k v _).mp h).resolve_left (u.isUnit.map barE).ne_zero
  · intro e; ext z; by_cases h : z ∈ bk k
    · obtain ⟨r,rfl⟩ := h; change 2^k*r∈_ ↔ 2^k*r∈_; rw [mulLine,mulLine,e]
    · exact iff_of_false (fun hh => h (lineIncl _ _ hh)) (fun hh => h (lineIncl _ _ hh))
-- Each line has relative index two in its ambient level, leaving no intermediate subgroup.
private lemma noMiddle (k : ℕ) (u : Bˣ) (G : AddSubgroup B) (lo : line k u ≤ G) (hi : G ≤ bk k) :
    G=line k u ∨ G=bk k := by
  have h := AddSubgroup.relIndex_mul_index (lineIncl k u)
  rw [levelIndex,lineIndex] at h
  have two := Nat.eq_of_mul_eq_mul_right (by positivity : 0<4^k) h
  have prod := AddSubgroup.relIndex_mul_relIndex _ _ _ lo hi; rw [two] at prod
  have h : (line k u).relIndex G=1 ∨ G.relIndex (bk k)=1 := by
    have a := Nat.dvd_prime (by decide : Nat.Prime 2) |>.mp (dvd_of_mul_right_eq _ prod)
    rcases a with a|a
    · exact Or.inl a
    · right; rw [a] at prod; omega
  rcases h with h|h
  · exact Or.inl (le_antisymm ((AddSubgroup.relIndex_eq_one.mp h)) lo)
  · exact Or.inr (le_antisymm hi (AddSubgroup.relIndex_eq_one.mp h))
private lemma levelLe (k : ℕ) (hk : 0 < k) : bk k ≤ O.toAddSubgroup := by
  rintro _ ⟨r, rfl⟩
  change ρ (((2:B)^k*r).im)=0
  rw [show ((2:B)^k*r).im=(2:D)^k*r.im from congrArg Prod.snd (scaleRe k r), map_mul,
      map_pow, map_ofNat]
  have zz : (2:ZMod 2)=0 := by decide
  rw [zz,zero_pow hk.ne',zero_mul]
private lemma imageLe (I : Ideal O) : downstairs I ≤ O.toAddSubgroup := by
  rintro _ ⟨r,_,rfl⟩; exact r.property
private lemma memberImage (I : Ideal O) (x : O) : (x:B) ∈ downstairs I ↔ x∈I :=
  ⟨fun ⟨_y,hy,e⟩ => Subtype.coe_injective e ▸ hy,fun h => ⟨_,h,rfl⟩⟩
private lemma generated (x : O) :
    downstairs (Ideal.span {x}) = O.toAddSubgroup.map (μ (x:B)) := by
  ext z; constructor
  · rintro ⟨a,ha,rfl⟩; obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha; exact ⟨_,b.2,rfl⟩
  · rintro ⟨b,hb,rfl⟩; exact ⟨x*⟨b,hb⟩,Ideal.mem_span_singleton.mpr ⟨_,rfl⟩,rfl⟩
-- Choose a member of the ideal of least depth. Multiplying it by the order fills its line;
-- minimality bounds the ideal above by the entire level.
private lemma classify (I : Ideal O) (hn : I ≠ ⊥) (ht : I ≠ ⊤) : ∃ k : ℕ, 0 < k ∧
    (downstairs I=bk k ∨ ∃ j : Fin 3, downstairs I=line k (W^j.val)) := by
  classical
  let S (k : ℕ) := ∃ u : Bˣ, (2:B)^k*u∈downstairs I
  have ex : ∃ k,S k := by
    obtain ⟨x,hx,xn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    obtain ⟨k,u,e⟩ := powerUnit x.val (fun h => xn (Subtype.ext h))
    exact ⟨k,u,e ▸ (memberImage I x).mpr hx⟩
  let k := Nat.find ex
  obtain ⟨u,hu⟩ := Nat.find_spec ex
  have lo : line k u ≤ downstairs I := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨z,hz,eq⟩ := hu
    refine ⟨⟨a,ha⟩*z,I.mul_mem_left _ hz,?_⟩
    change a*z.val = (2:B)^k*u*a; rw [mul_comm]; exact congrArg (·*a) eq
  have hi : downstairs I ≤ bk k := by
    intro y hy; by_cases z : y=0
    · rw [z]; exact AddSubgroup.zero_mem _
    · obtain ⟨n,v,e⟩ := powerUnit y z
      have le := Nat.find_min' ex (show S n from ⟨v,e ▸ hy⟩)
      exact ⟨2^(n-k)*(v:B), by change (2:B)^k*(_*_) = y; rw [← mul_assoc, ←pow_add,
          Nat.add_sub_of_le le, e]⟩
  have pos : 0<k := by
    by_contra! bad; have zero : k=0 := by omega
    have incl : (u:B)∈downstairs I := by
      simpa only [show Nat.find ex=k from rfl, zero, pow_zero, one_mul] using hu
    have um := (residue _).mp (imageLe I incl)
    have ub := um.resolve_left (u.isUnit.map barE).ne_zero
    have inv : (↑u⁻¹:B)∈O := (residue _).mpr (Or.inr (by
      have eq := congrArg barE (Units.inv_mul u); rw [map_mul,ub,mul_one,map_one] at eq; exact eq))
    let v : O := ⟨u,imageLe I incl⟩; have mem := (memberImage I v).mp incl
    apply ht; apply (Ideal.eq_top_iff_one _).mpr
    convert I.mul_mem_left (⟨_,inv⟩ : O) mem using 1; exact Subtype.ext u.inv_mul.symm
  refine ⟨k,pos,?_⟩; rcases noMiddle k u _ lo hi with e|e
  · obtain ⟨j,hj,_⟩ := residues u; exact Or.inr ⟨j,e.trans ((sameLine k).mpr hj)⟩
  · exact Or.inl e
private lemma downstairs_inj : Function.Injective downstairs := by
  intro I J e; ext x; rw [← memberImage I, e, memberImage J]
private lemma idx (I : Ideal O) : I.toAddSubgroup.index*2=(downstairs I).index := by
  rw [downstairs, AddSubgroup.index_map_of_injective _ Subtype.val_injective]
  have eq : O.subtype.toAddMonoidHom.range=O.toAddSubgroup := by
    ext; exact ⟨fun ⟨x,h⟩ => h ▸ x.2,fun h => ⟨⟨_,h⟩,rfl⟩⟩
  rw [eq,baseIndex]
private noncomputable def fullI (k : ℕ) : Ideal O := (Ideal.span {((2:B)^k)}).comap O.subtype
private lemma fullImg (k : ℕ) (hk : 0 < k) : downstairs (fullI k) = bk k := by
  ext z; constructor
  · rintro ⟨y,hy,rfl⟩; obtain ⟨r,e⟩ := Ideal.mem_span_singleton.mp hy; exact ⟨r,e.symm⟩
  · rintro h; exact ⟨⟨z,levelLe k hk h⟩,Ideal.mem_span_singleton.mpr (h.imp fun a e => e.symm),rfl⟩
private noncomputable def linI (k : ℕ) (hk : 0 < k) (u : Bˣ) : Ideal O := Ideal.span
  {⟨2^k*(u:B),levelLe k hk (show 2^k*(u:B)∈bk k from ⟨_,rfl⟩)⟩}
private lemma linImg (k : ℕ) (hk : 0 < k) (u : Bˣ) : downstairs (linI k hk u) = line k u :=
  generated _

private noncomputable def idealAt (k : ℕ) : Option (Fin 3) → Ideal O
  | none => fullI (k+1)
  | some j => linI (k+1) (by omega) (W^j.val)
private lemma shapeImg (k : ℕ) (s : Option (Fin 3)) : downstairs (idealAt k s) =
    s.elim (bk (k+1)) (fun j => line (k+1) (W^j.val)) := by
  cases s with
  | none => exact fullImg _ (by omega)
  | some j => exact linImg (k+1) (by omega) _
private lemma shapeIndex (k : ℕ) (s : Option (Fin 3)) : (idealAt k s).toAddSubgroup.index =
    2^(2*k+(if s.isSome then 2 else 1)) := by
  have h := idx (idealAt k s); rw [shapeImg] at h
  have e : (4:ℕ)^k=2^(2*k) := by rw [pow_mul]; norm_num
  cases s with
  | none => change _ * 2=(bk (k+1)).index at h; rw [levelIndex,pow_succ,e] at h
            change _ = 2^(2*k+1); rw [pow_succ]; omega
  | some j => change _ * 2=(line (k+1) (W^j.val)).index at h; rw [lineIndex,pow_succ,e] at h
              change _ = 2^(2*k+2); rw [pow_succ,pow_succ]; omega
private lemma shapeInj : Function.Injective (fun v : ℕ × Option (Fin 3) => idealAt v.1 v.2) := by
  rintro ⟨k,s⟩ ⟨l,t⟩ h
  have eq := congrArg (fun I : Ideal O => I.toAddSubgroup.index) h
  change (idealAt k s).toAddSubgroup.index = (idealAt l t).toAddSubgroup.index at eq
  rw [shapeIndex,shapeIndex] at eq
  have ex := Nat.pow_right_injective (by decide : 1<(2:ℕ)) eq
  cases s with
  | none => cases t with
            | none => simp at ex; congr 1
            | some t => simp at ex; omega
  | some s => cases t with
              | none => simp at ex; omega
              | some t =>
                change 2*k+2=2*l+2 at ex; have same : k=l := by omega
                subst l
                have lines : line (k+1) (W^s.val) = line (k+1) (W^t.val) := by
                  simpa only [shapeImg,Option.elim_some] using congrArg downstairs h
                obtain ⟨_,_,uniq⟩ := residues (W^s.val)
                have e := (uniq _ rfl).trans (uniq _ ((sameLine _).mp lines)).symm
                rw [e]
private lemma shapePrincipal (k : ℕ) (s : Option (Fin 3)) : (idealAt k s).IsPrincipal ↔
    s.isSome := by
  cases s with
  | some j => exact ⟨fun _ => rfl,fun _ => ⟨_,rfl⟩⟩
  | none =>
    refine ⟨fun ⟨z,h⟩ => ?_,fun h => by cases h⟩
    have eq : bk (k+1) = O.toAddSubgroup.map (μ (z:B)) := by
      rw [← fullImg _ (by omega),← generated]; exact congrArg downstairs h
    have nz : (z:B)≠0 := by
      intro hz; have h₁ : (2:B)^(k+1)*1∈bk (k+1) := ⟨1,rfl⟩
      rw [eq] at h₁; obtain ⟨r,_,er⟩ := h₁
      change z.val*r=2^(k+1)*1 at er; rw [hz,zero_mul] at er
      exact one_ne_zero (cancelTwo (k+1) (by simpa only [mul_zero] using er.symm))
    obtain ⟨l,u,zu⟩ := powerUnit z.val nz
    rw [zu] at eq; have i := congrArg AddSubgroup.index eq
    change (bk (k+1)).index=(line l u).index at i; rw [levelIndex,lineIndex] at i
    have powfour (j : ℕ) : 4^j=2^(2*j) := by rw [pow_mul]; norm_num
    rw [powfour,powfour,← pow_succ'] at i
    have impossible := Nat.pow_right_injective (by decide : 1<(2:ℕ)) i; omega
private lemma complete (I : Ideal O) (hn : I ≠ ⊥) (ht : I ≠ ⊤) :
    ∃! v : ℕ × Option (Fin 3), I=idealAt v.1 v.2 := by
  obtain ⟨k,hk,shape⟩ := classify I hn ht
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨v,hv⟩ : ∃ s : Option (Fin 3), I=idealAt l s := by
    rcases shape with e|⟨j,e⟩
    · exact ⟨none,downstairs_inj (e.trans (fullImg _ hk).symm)⟩
    · exact ⟨some j,downstairs_inj (e.trans (linImg _ hk _).symm)⟩
  exact ⟨(l,v),hv,fun _ e => shapeInj (e.symm.trans hv)⟩
private lemma proper (k : ℕ) (s : Option (Fin 3)) : idealAt k s ≠ ⊥ ∧ idealAt k s ≠ ⊤ := by
  constructor
  · let z : B := (2:B)^(k+1)*(s.elim 1 (fun j => ((W^j.val:Bˣ):B)))
    have hz : z ∈ downstairs (idealAt k s) := by
      rw [shapeImg]; cases s with
      | none => exact ⟨1,rfl⟩
      | some j => exact (mulLine _ _ _).mpr (Or.inr rfl)
    have nz : z ≠ 0 := by
      intro h; have e := cancelTwo (k+1) (h.trans (mul_zero _).symm)
      cases s with
      | none => exact one_ne_zero e
      | some j => exact (W^j.val).ne_zero e
    intro b; rw [b] at hz; obtain ⟨r,hr,eq⟩ := hz
    exact nz (eq.symm.trans (congrArg Subtype.val (show r=0 from hr)))
  · intro h; have q := shapeIndex k s; rw [h] at q
    change (⊤ : AddSubgroup O).index=_ at q; rw [AddSubgroup.index_top] at q
    have pos : 0<2*k+(if s.isSome then 2 else 1) := by split <;> omega
    exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) pos.ne').ne q

private abbrev byIndex (n : ℕ) := {I : Ideal O // I≠⊥ ∧ I.toAddSubgroup.index=2^n}
private lemma indexWitness {n : ℕ} (hn : 0 < n) (I : byIndex n) :
    ∃ (k : ℕ) (s : Option (Fin 3)), I.val=idealAt k s ∧ 2*k+(if s.isSome then 2 else 1)=n := by
  have htop : I.val≠⊤ := by
    intro z; have e := I.2.2; rw [z] at e; change (⊤ : AddSubgroup O).index=2^n at e
    exact (one_lt_pow₀ (by decide : 1<(2:ℕ)) hn.ne').ne (AddSubgroup.index_top.symm.trans e)
  obtain ⟨v,ev,_⟩ := complete I.val I.2.1 htop
  exact ⟨v.1,v.2,ev,Nat.pow_right_injective (by decide : 1<2) ((shapeIndex ..).symm.trans
    ((congrArg (fun J : Ideal O => J.toAddSubgroup.index) ev).symm.trans I.2.2))⟩
private lemma c0 : Nat.card (byIndex 0)=1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨⊤,top_ne_bot,AddSubgroup.index_top⟩,fun I => Subtype.ext ?_⟩
  have top := AddSubgroup.index_eq_one.mp (by simpa using I.2.2 : I.val.toAddSubgroup.index=1)
  apply top_unique; intro z _; change z ∈ I.val.toAddSubgroup; rw [top]; trivial
private lemma cOdd (k : ℕ) : Nat.card (byIndex (2*k+1))=1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨idealAt k none,(proper k none).1,shapeIndex k none⟩,fun I => Subtype.ext ?_⟩
  obtain ⟨l,s,h,e⟩ := indexWitness (by omega) I
  cases s <;> simp at e
  · exact (show l=k by omega) ▸ h
  · omega
private lemma cEven (k : ℕ) : Nat.card (byIndex (2*k+2))=3 := by
  let f (j : Fin 3) : byIndex (2*k+2) := ⟨idealAt k (some j),(proper ..).1,shapeIndex ..⟩
  have inj : Function.Injective f := fun a b h => Option.some.inj (congrArg Prod.snd
    (shapeInj (a₁ := (k,some a)) (a₂ := (k,some b)) (congrArg Subtype.val h)))
  have onto : Function.Surjective f := by
    intro I; obtain ⟨l,s,h,e⟩ := indexWitness (by omega) I; cases s with
    | none => simp at e; omega
    | some j => change 2*l+2=2*k+2 at e; have same : k=l := by omega
                subst l; exact ⟨j,Subtype.ext h.symm⟩
  simpa using (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm
private noncomputable abbrev series : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Nat.card (byIndex n) : ℤ)
private lemma seriesEq : series*(1-PowerSeries.X^2) = 1+PowerSeries.X+2*PowerSeries.X^2 := by
  ext n; rw [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow']
  cases n with
  | zero => norm_num [series,PowerSeries.coeff_mk,PowerSeries.coeff_X_pow,c0]
  | succ n => cases n with
    | zero => norm_num [series,PowerSeries.coeff_mk,PowerSeries.coeff_X_pow,cOdd 0]
    | succ n =>
      have diffCount : (Nat.card (byIndex (n+2)):ℤ) - Nat.card (byIndex n) = if n=0 then 2
          else 0 := by
        by_cases z : n=0
        · subst n; norm_num [c0, cEven 0]
        · rw [ite_eq_right z]; rcases Nat.even_or_odd n with ⟨r,e⟩|⟨r,e⟩
          · have pos : 0<r := by omega
            rw [show n+2=2*r+2 by omega,show n=2*(r-1)+2 by omega,cEven,cEven]; norm_num
          · rw [show n+2=2*(r+1)+1 by omega,show n=2*r+1 by omega,cOdd,cOdd]; norm_num
      simpa [series,PowerSeries.coeff_mk,PowerSeries.coeff_X_pow,PowerSeries.coeff_X,
        PowerSeries.coeff_one, PowerSeries.coeff_mul_X_pow', Nat.add_comm,
            Nat.add_left_comm] using diffCount
private lemma conductor (z : B) : (∀ b : B, z*b∈O) ↔ (2:B)∣z := by
  constructor
  · intro h; have z0 := h 1; rw [mul_one] at z0; change ρ z.im=0 at z0
    have w0 := h w; change ρ (z.re*1+z.im*0+(-1)*z.im*1)=0 at w0
    rw [twoDvd,← rzero,← rzero]; exact ⟨by simpa [z0] using w0,z0⟩
  · rintro ⟨c,rfl⟩ b; have h := levelLe 1 (by decide) (show (2:B)^1*(c*b)∈bk 1 from ⟨_,rfl⟩)
    change ((2:B)^1*(c*b))∈O at h; simpa only [pow_one,mul_assoc] using h
private lemma asOrder (z : B) : z∈O ↔ ∃ a b : D, z=algebraMap D B a+algebraMap D B b*(1+2*w) := by
  have re1 : (1:B).re=1 := rfl
  have im1 : (1:B).im=0 := rfl
  change ρ z.im=0 ↔ _; rw [rzero]; constructor
  · rintro ⟨b,h⟩; refine ⟨z.re-b,b,?_⟩
    ext <;> simp [w,QuadraticAlgebra.omega,show (2:B)=1+1 by norm_num,h,re1,im1]; ring
  · rintro ⟨a,b,rfl⟩; refine ⟨b,?_⟩
    simp [w,QuadraticAlgebra.omega,show (2:B)=1+1 by norm_num,re1,im1]; ring

local notation "𝔻₂" => Localization.AtPrime (Ideal.span {(2 : ℤ)})
local notation "𝔹₂" => QuadraticAlgebra 𝔻₂ (-1) (-1)

set_option maxHeartbeats 1200000 in
-- Elaborate the localized orders and their additive quotient indices together.
/-- **Every ideal at the conductor of the quadratic order of radicand minus three.**
Localize the rational integers at two and adjoin a root $w$ of $w^2+w+1=0$ to get the ring
$B$. In the suborder $R$ the coefficient of $w$ is even: equivalently, $R$ is generated by
$1+2w=\sqrt{-3}$ over the localized integers. Its conductor is $2B$.
For each $k\ge1$ the nonzero proper ideals are $2^kB$ and the three principal ideals
$2^kw^jR$ for $j=0,1,2$. They are all distinct. The first is not principal and has index
$2^{2k-1}$; the others have index $2^{2k}$. With the unit ideal included, the generating
series by index exponent is $(1+T+2T^2)/(1-T^2)$.

Source: posed as an exercise in Andrew Sutherland, MIT 18.785 Number Theory I, Fall 2021,
Problem Set 2, Problem 1(g), p. 2,
<https://math.mit.edu/classes/18.785/2021fa/ProblemSet2.pdf#page=2>. The exercise asks for
a bad localization; the complete classification, indices and series are derived here. -/
public theorem minus_three_local_conductor_ideal_census :
    letI _conductorTwoPrime : (Ideal.span {(2:ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by decide)).mpr (by norm_num)
    let w : 𝔹₂ := QuadraticAlgebra.omega
    ∃ R : Subring 𝔹₂,
      (∀ x : 𝔹₂, x∈R ↔ (2:𝔻₂) ∣ x.im) ∧
      (∀ x : 𝔹₂, x∈R ↔ ∃ a b : 𝔻₂,
        x=algebraMap 𝔻₂ 𝔹₂ a+algebraMap 𝔻₂ 𝔹₂ b*(1+2*w)) ∧
      (1+2*w)^2=(-3:𝔹₂) ∧ (∀ x : 𝔹₂, (∀ b : 𝔹₂, x*b∈R) ↔ (2:𝔹₂)∣x) ∧
      ∃ J : ℕ → Option (Fin 3) → Ideal R,
        (∀ (k : ℕ) (s : Option (Fin 3)), let I := J k s
          I ≠ ⊥ ∧ I ≠ ⊤ ∧
          ((fun x : R => (x:𝔹₂)) '' (I : Set R)) =
            s.elim (Set.range (fun b : 𝔹₂ => 2^(k+1)*b)) (fun j =>
              Set.range (fun b : R => (2:𝔹₂)^(k+1)*w^j.val*(b:𝔹₂))) ∧
          I.toAddSubgroup.index=2^(2*k+if s.isSome then 2 else 1) ∧ (I.IsPrincipal ↔ s.isSome)) ∧
        (∀ I : Ideal R, I≠⊥ → I≠⊤ → ∃! v : ℕ × Option (Fin 3), I=J v.1 v.2) ∧
        ((PowerSeries.mk (fun n => (Nat.card {I : Ideal R // I≠⊥ ∧
            I.toAddSubgroup.index=2^n} : ℤ)))*
          (1-PowerSeries.X^2) = (1+PowerSeries.X+2*PowerSeries.X^2 : PowerSeries ℤ)) := by
  dsimp only
  refine ⟨O,fun x => rzero x.im,asOrder,?_,conductor,idealAt,fun k s => ?_,complete,seriesEq⟩
  · change (1+2*w)^2=(-3:B)
    have e : w^2=(-1:B)+(-1:B)*w := by simpa [w,Algebra.smul_def] using
      (QuadraticAlgebra.omega_pow_two_eq_add (R := D) (a := (-1:D)) (b := (-1:D)))
    linear_combination 4*e
  · refine ⟨(proper k s).1,(proper k s).2,?_,shapeIndex k s,shapePrincipal k s⟩
    cases s with
    | none => exact congrArg (fun H : AddSubgroup B => (H : Set B)) (shapeImg k none)
    | some j =>
      have e := congrArg (fun H : AddSubgroup B => (H : Set B)) (shapeImg k (some j))
      refine e.trans ?_; ext z; constructor
      · rintro ⟨b,hb,rfl⟩; exact ⟨⟨b,hb⟩,rfl⟩
      · rintro ⟨b,rfl⟩; exact ⟨b.val,b.2,rfl⟩

end MetaMathlibExt
