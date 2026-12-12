/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Finset

private abbrev Mat := (ℕ × ℕ) × (ℕ × ℕ)
private def height (m : Mat) := max (max m.1.1 m.1.2) (max m.2.1 m.2.2)
private def pos (m : Mat) := m.1.1*m.2.2 = m.1.2*m.2.1+1
private abbrev Shell (n : ℕ) := {m : Mat // height m=n ∧ pos m}
private abbrev Box (n : ℕ) := {m : Mat // height m≤n ∧ pos m}
private def between (n b : ℕ) := b < n ∧ n.Coprime b
private abbrev Residue (n : ℕ) := {b : ℕ // between n b}
private lemma residueCard (n : ℕ) : Nat.card (Residue n)=n.totient := by
  exact (Nat.totient_eq_card_lt_and_coprime n).symm
private lemma uniqueMax {n a b c d : ℕ} (hn : 1 < n) (h : max (max a b) (max c d) = n)
    (det : a * d = b * c + 1) :
    (a=n ∧ b < n ∧ c<n ∧ d<n) ∨ (b=n ∧ a<n ∧ c<n ∧ d<n) ∨
    (c=n ∧ a<n ∧ b < n ∧ d<n) ∨ (d=n ∧ a<n ∧ b < n ∧ c<n) := by
  have bounds : (a≤n ∧ b≤n) ∧ c≤n ∧ d≤n := by
    simpa only [max_le_iff] using h.le
  have split : n≤a ∨ n≤b ∨ n≤c ∨ n≤d := by simpa [le_max_iff,or_assoc] using h.ge
  clear h
  have ab : a≠n ∨ b≠n := by
    by_contra! bad; rw [bad.1,bad.2] at det
    have h : n∣1 := (Nat.dvd_add_iff_right (dvd_mul_right n c)).mpr (det ▸ dvd_mul_right n d)
    exact hn.not_ge (Nat.le_of_dvd Nat.zero_lt_one h)
  have ac : a≠n ∨ c≠n := by
    by_contra! bad; rw [bad.1,bad.2] at det
    have h : n∣1 := (Nat.dvd_add_iff_right (dvd_mul_left n b)).mpr (det ▸ dvd_mul_right n d)
    exact hn.not_ge (Nat.le_of_dvd Nat.zero_lt_one h)
  have bd : b≠n ∨ d≠n := by
    by_contra! bad; rw [bad.1,bad.2] at det
    have h : n∣1 := (Nat.dvd_add_iff_right (dvd_mul_right n c)).mpr (det ▸ dvd_mul_left n a)
    exact hn.not_ge (Nat.le_of_dvd Nat.zero_lt_one h)
  have cd : c≠n ∨ d≠n := by
    by_contra! bad; rw [bad.1,bad.2] at det
    have h : n∣1 := (Nat.dvd_add_iff_right (dvd_mul_left n b)).mpr (det ▸ dvd_mul_left n a)
    exact hn.not_ge (Nat.le_of_dvd Nat.zero_lt_one h)
  have ad : a≠n ∨ d≠n := by
    by_contra! bad; have hb : b≤n-1 := by omega
    have hc : c≤n-1 := by omega
    have cmp := Nat.mul_le_mul hb hc; rw [bad.1,bad.2] at det
    have e : n=n-1+1 := by omega
    nlinarith [e,congrArg (·*n) e,congrArg (·*(n-1)) e]
  have bc : b≠n ∨ c≠n := by
    by_contra! bad; rw [bad.1,bad.2] at det
    have := Nat.mul_le_mul (show a≤n by omega) (show d≤n by omega); omega
  omega

-- A prescribed large entry, its adjacent entry, and its sign determine the opposite column.
private lemma cell {n b : ℕ} (hn : 1 < n) (hb : b < n) (neg : Bool) :
    (∃! cd : ℕ × ℕ, cd.1 < n ∧ cd.2<n ∧
      (if neg then b*cd.1=n*cd.2+1 else n*cd.2=b*cd.1+1)) ↔ n.Coprime b := by
  let cellNonzero : NeZero n := ⟨by omega⟩
  let sg : ZMod n := if neg then 1 else -1
  have modEq (c d : ℕ) (det : if neg then b*c=n*d+1 else n*d=b * c + 1) :
      (b:ZMod n)*c=sg := by
    cases neg <;> dsimp [sg] at det ⊢
    · have h := congrArg (Nat.cast : ℕ → ZMod n) det; push_cast at h
      rw [ZMod.natCast_self,zero_mul] at h
      exact (by linear_combination -h : (b:ZMod n)*c= -1)
    · have h := congrArg (Nat.cast : ℕ → ZMod n) det; push_cast at h; simpa using h
  constructor
  · rintro ⟨⟨c,d⟩,⟨_,_,det⟩,_⟩; have h := modEq c d det
    have us : IsUnit sg := by cases neg <;> simp [sg]
    exact ((ZMod.isUnit_iff_coprime b n).mp (isUnit_of_mul_isUnit_left (h ▸ us))).symm
  · intro cop
    let u := ZMod.unitOfCoprime b cop.symm
    let c := ((↑u⁻¹:ZMod n)*sg).val
    have hc : c<n := ZMod.val_lt _
    have cval : (c:ZMod n)= ↑u⁻¹*sg := ZMod.natCast_zmod_val _
    have mult : (b:ZMod n)*c=sg := by
      rw [cval,← mul_assoc,← show (↑u:ZMod n)=(b:ZMod n) from rfl,Units.mul_inv,one_mul]
    have unique (c' d' : ℕ) (hc' : c'<n)
        (det : if neg then b*c'=n*d'+1 else n*d'=b*c'+1) : c'=c := by
      have qq := modEq c' d' det
      have hh : (c':ZMod n) = c := u.isUnit.mul_left_cancel (qq.trans mult.symm)
      simpa only [ZMod.val_natCast_of_lt hc',ZMod.val_natCast_of_lt hc] using congrArg ZMod.val hh
    have bc : b*c<n*n := Nat.mul_lt_mul_of_lt_of_le hb (le_of_lt hc) (by omega)
    cases neg with
    | false =>
      have h : (b*c+1 : ℕ) % n=0 := by
        apply Nat.mod_eq_zero_of_dvd; apply (ZMod.natCast_eq_zero_iff ..).mp
        push_cast; dsimp [sg] at mult; rw [mult]; ring
      let d := (b * c + 1)/n
      have hd : n*d=b*c+1 := Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr h)
      have bound : b*c+1 < n*n := by
        have z := Nat.mul_le_mul (show b≤n-1 by omega) (show c≤n-1 by omega)
        have e : n=n-1+1 := by omega
        nlinarith [congrArg (·*n) e,congrArg (·*(n-1)) e]
      refine ⟨(c,d),⟨hc,(Nat.lt_of_mul_lt_mul_left (hd ▸ bound)),hd⟩,?_⟩
      rintro ⟨v,w⟩ ⟨hv,_,e⟩; have hvc := unique v w hv e
      dsimp at e; subst v
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (e.trans hd.symm))
    | true =>
      have e : b*c≡1 [MOD n] := (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; exact mult)
      have rem : (b*c)%n=1 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hn] using e
      let d := (b*c)/n
      have hd : b*c=n*d+1 := by dsimp [d]; have e := Nat.mod_add_div (b*c) n; omega
      have bound : d<n := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using bc)
      refine ⟨(c,d),⟨hc,bound,hd⟩,?_⟩
      rintro ⟨v,w⟩ ⟨hv,_,ee⟩; have hvc := unique v w hv ee
      change b*v=n*w+1 at ee; subst v
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by omega : 0 < n)
        (Nat.add_right_cancel (ee.symm.trans hd)))

private def encode (n : ℕ) (m : Mat) : Fin 4 × ℕ :=
  if m.1.1=n then (0,m.1.2) else if m.1.2=n then (1,m.1.1)
  else if m.2.1=n then (2,m.2.2) else (3,m.2.1)
private def decode (n : ℕ) (i : Fin 4) (b c d : ℕ) : Mat :=
  ![((n,b),(c,d)),((b,n),(d,c)),((c,d),(n,b)),((d,c),(b,n))] i
private abbrev Payload := Fin 4 × ℕ × ℕ × ℕ
private def raw (n : ℕ) (m : Mat) : Payload :=
  let ((a,b),(c,d)) := m
  if a=n then (0,b,c,d) else if b=n then (1,a,d,c)
  else if c=n then (2,d,a,b) else (3,c,b,a)
private def dataOK (n : ℕ) (v : Payload) : Prop :=
  let (i,b,c,d) := v
  b < n ∧ c<n ∧ d<n ∧ (if i=1 ∨ i=2 then b*c=n*d+1 else n*d=b * c + 1)
private def build (n : ℕ) (v : Payload) : Mat := decode n v.1 v.2.1 v.2.2.1 v.2.2.2
private lemma build_spec {n : ℕ} (v : Payload) (h : dataOK n v) :
    (height (build n v)=n ∧ pos (build n v)) ∧ raw n (build n v)=v := by
  rcases v with ⟨i,b,c,d⟩; rcases h with ⟨hb,hc,hd,e⟩
  fin_cases i <;> simp [build,decode,raw,height,pos, hb.ne,hc.ne,hd.ne,
    mul_comm, hb.le,hc.le,hd.le] at e ⊢ <;> omega
private lemma raw_spec {n : ℕ} (hn : 1 < n) (m : Shell n) :
    dataOK n (raw n m.1) ∧ build n (raw n m.1)=m.1 := by
  obtain ⟨⟨⟨a,b⟩,c,d⟩,hm,e⟩ := m; change a*d=b*c+1 at e
  change max (max a b) (max c d)=n at hm
  change dataOK n (raw n ((a,b),(c,d))) ∧ build n (raw n ((a,b),(c,d)))=((a,b),(c,d))
  obtain h|h|h|h := uniqueMax hn hm e
  all_goals obtain ⟨H,ha,hb,hc⟩ := h; clear hm; subst n
  all_goals simp [raw,dataOK,build,decode,ha.ne,hb.ne,hc.ne,ha,hb,hc,mul_comm] at e ⊢; omega
private lemma copOf {n b c d : ℕ} (ne : Bool)
    (e : if ne then b * c = n * d + 1 else n * d = b * c + 1) : n.Coprime b := by
  let g := n.gcd b
  have p : g ∣ n*d := dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) d
  have q : g ∣ b*c := dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) c
  apply Nat.dvd_one.mp
  cases ne <;> simp only [Bool.false_eq_true,↓reduceIte] at e
  · exact (Nat.dvd_add_iff_right q).mpr (show g ∣ b*c+1 from e ▸ p)
  · exact (Nat.dvd_add_iff_right p).mpr (show g ∣ n*d+1 from e ▸ q)
private lemma shellCard (n : ℕ) (hn : 1 < n) : Nat.card (Shell n) = 4*n.totient := by
  classical
  let e : Shell n ≃ {v // dataOK n v} :=
    { toFun := fun m ↦ ⟨raw n m.val,(raw_spec hn m).1⟩
      invFun := fun v ↦ ⟨build n v.val,(build_spec v.val v.property).1⟩
      left_inv := fun m ↦ Subtype.ext (raw_spec hn m).2
      right_inv := fun v ↦ Subtype.ext (build_spec v.val v.property).2 }
  let tag (i : Fin 4) := decide (i=1 ∨ i=2)
  have complete (v : {v // dataOK n v}) : n.Coprime v.val.2.1 := by
    obtain ⟨⟨i,b,c,d⟩,hb,hc,hd,h⟩ := v
    exact copOf (tag i) (by simpa [tag] using h)
  let enc (v : {v // dataOK n v}) : Fin 4 × Residue n :=
    (v.val.1,⟨v.val.2.1,v.property.1,complete v⟩)
  have unique (i : Fin 4) (b : Residue n) := (cell hn b.2.1 (tag i)).mpr b.2.2
  have sur : Function.Surjective enc := by
    rintro ⟨i,b⟩; obtain ⟨⟨c,d⟩,⟨hc,hd,h⟩,_⟩ := unique i b
    refine ⟨⟨(i,b.val,c,d),b.2.1,hc,hd,?_⟩,rfl⟩; simpa [tag] using h
  have inj : Function.Injective enc := by
    rintro ⟨⟨i,b,c,d⟩,hb,hc,hd,h⟩ ⟨⟨j,f,g,l⟩,hf,hg,hl,h'⟩ eq
    obtain rfl : i=j := congrArg Prod.fst eq
    obtain rfl : b=f := congrArg (fun a : Fin 4 × Residue n ↦ a.2.val) eq
    have cop := copOf (tag i) (by simpa [tag] using h : if tag i then b*c=n*d+1 else n*d=b * c + 1)
    have U := unique i ⟨b,hb,cop⟩
    have cd : (c,d)=(g,l) := U.unique ⟨hc,hd,by simpa [tag] using h⟩ ⟨hg,hl,by simpa [tag] using h'⟩
    exact Subtype.ext (congrArg (fun p : ℕ × ℕ ↦ (i,b,p)) cd)
  rw [Nat.card_congr (e.trans (Equiv.ofBijective enc ⟨inj,sur⟩)), Nat.card_prod,
    Nat.card_fin,residueCard]
private theorem finiteBox (n : ℕ) : Finite (Box n) := by
  let f (m : Box n) : Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1) :=
    (⟨m.val.1.1,by have h := m.2.1; unfold height at h; omega⟩,
     ⟨m.val.1.2,by have h := m.2.1; unfold height at h; omega⟩,
     ⟨m.val.2.1,by have h := m.2.1; unfold height at h; omega⟩,
     ⟨m.val.2.2,by have h := m.2.1; unfold height at h; omega⟩)
  apply Finite.of_injective f; rintro ⟨⟨⟨a,b⟩,c,d⟩,hm⟩ ⟨⟨⟨v,w⟩,x,y⟩,hn⟩ eq
  simp only [f,Prod.mk.injEq,Fin.mk.injEq] at eq; obtain ⟨rfl,rfl,rfl,rfl⟩ := eq; rfl
private lemma boxCard (n : ℕ) (hn : 0 < n) : Nat.card (Box n)=4*(∑ k∈Icc 1 n,k.totient)-1 := by
  classical
  induction n,hn using Nat.le_induction with
  | base =>
    let a : Fin 3 → Box 1 := ![⟨((1,0),(0,1)),by norm_num [height,pos]⟩,
      ⟨((1,0),(1,1)),by norm_num [height,pos]⟩,
      ⟨((1,1),(0,1)),by norm_num [height,pos]⟩]
    have bij : Function.Bijective a := by
      constructor
      · intro x y; fin_cases x <;> fin_cases y <;> decide
      · rintro ⟨⟨⟨b,c⟩,d,e⟩,h,p⟩; change max (max b c) (max d e)≤1 at h; change b*e=c*d+1 at p
        have B : b≤1 := by omega
        have C : c≤1 := by omega
        have D : d≤1 := by omega
        have E : e≤1 := by omega
        interval_cases b <;> interval_cases c <;> interval_cases d <;> interval_cases e <;>
          norm_num at p <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective a bij),Nat.card_fin]; decide
  | succ n hn ih =>
    let e : Box (n+1) ≃ Box n ⊕ Shell (n+1) :=
      { toFun := fun m ↦ if h : height m.val≤n then .inl ⟨m.val,h,m.2.2⟩
          else .inr ⟨m.val,by have := m.2.1; omega,m.2.2⟩
        invFun := fun m ↦ match m with
          | .inl a => ⟨a.val,a.2.1.trans (Nat.le_succ n),a.2.2⟩
          | .inr a => ⟨a.val,a.2.1.le,a.2.2⟩
        left_inv := fun m ↦ by by_cases h : height m.val≤n <;> simp [h]
        right_inv := fun m ↦ by cases m with
          | inl a => simp only [dite_eq_left a.2.1]
          | inr a => simp only [dite_eq_right (show ¬height a.val≤n by rw [a.2.1]; omega)] }
    let bigFinite := finiteBox (n+1)
    let boundsFinite := finiteBox n
    let shellFinite := Finite.of_injective
      (fun m : Shell (n+1) ↦ (⟨m.val,m.2.1.le,m.2.2⟩ : Box (n+1)))
      (fun _ _ eq ↦ Subtype.ext (congrArg (fun v : Box (n+1) ↦ v.val) eq))
    rw [Nat.card_congr e,Nat.card_sum,ih,shellCard _ (by omega),sum_Icc_succ_top (by omega)]
    have positive : 1≤∑ k∈Icc 1 n,k.totient := by
      exact (by simpa using
        single_le_sum (f:=Nat.totient) (fun _ _ ↦ Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl,hn⟩))
    omega

private def whole (x : ℝ) := ∃ z : ℤ, x=z
private lemma wholeSub {x y : ℝ} (h : whole x) (t : whole y) : whole (x-y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := t; exact ⟨a-b,by push_cast; ring⟩
private lemma wholePair (s t : ℤ) (a b : ℕ) : whole ((s:ℝ)*a+t*b) :=
  ⟨s*a+t*b,by push_cast; ring⟩

/-- A lattice triangle with a vertex at the origin is elementary when its only lattice points are
its three vertices. -/
public def elementaryAtOrigin (u v : ℕ × ℕ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s+t ≤ 1 →
    (∃ i : ℤ, s*u.1+t*v.1=i) → (∃ i : ℤ, s*u.2+t*v.2=i) →
    (s=0 ∧ t=0) ∨ (s=1 ∧ t=0) ∨ (s=0 ∧ t=1)

private lemma allIntegral {a b c d : ℕ} (el : elementaryAtOrigin (a, b) (c, d))
    {s t : ℝ} (h : whole (s * a + t * c)) (g : whole (s * b + t * d)) : whole s ∧ whole t := by
  let x := Int.fract s; let y := Int.fract t
  have hx := Int.fract_nonneg s; have hy := Int.fract_nonneg t
  have hx' := Int.fract_lt_one s; have hy' := Int.fract_lt_one t
  change 0≤x at hx; change 0≤y at hy; change x<1 at hx'; change y<1 at hy'
  have step (v w : ℕ) (H : whole (s*v+t*w)) : whole (x*v+y*w) := by
    have e : x*v+y*w=(s*v+t*w)-((⌊s⌋:ℝ)*v+⌊t⌋*w) := by
      change (s-⌊s⌋)*v+(t-⌊t⌋)*w=_; ring
    exact e ▸ wholeSub H (wholePair ⌊s⌋ ⌊t⌋ v w)
  have ha := step a c h; have hb := step b d g
  have zero : x=0 ∧ y=0 := by
    by_cases small : x+y≤1
    · rcases el x y hx hy small ha hb with h|h|h <;> grind
    have refl (v w : ℕ) (H : whole (x*v+y*w)) : whole ((1-x)*v+(1-y)*w) := by
      rw [show (1-x)*v+(1-y)*w=(v+w:ℕ)-(x*v+y*w) by push_cast; ring]
      exact wholeSub ⟨((v+w:ℕ):ℤ),by norm_cast⟩ H
    rcases el (1-x) (1-y) (by linarith) (by linarith) (by linarith) (refl _ _ ha)
      (refl _ _ hb) with h|h|h <;> exfalso <;> linarith
  exact ⟨⟨⌊s⌋,sub_eq_zero.mp zero.1⟩,⟨⌊t⌋,sub_eq_zero.mp zero.2⟩⟩
private lemma determinant {a b c d : ℕ} (orient : b * c < a * d) :
    elementaryAtOrigin (a,b) (c,d) ↔ a*d=b*c+1 := by
  let D : ℤ := (a:ℤ)*d-b*c
  have dp : 0<D := sub_pos.mpr (by exact_mod_cast orient)
  have dn : (D:ℝ)≠0 := by exact_mod_cast dp.ne'
  have eq : (D:ℝ)=(a:ℝ)*d-b*c := by dsimp [D]; push_cast; ring
  constructor
  · intro el
    have first : whole ((d:ℝ)/D) ∧ whole (-(b:ℝ)/D) := by
      apply allIntegral el
      · refine ⟨1,?_⟩; field_simp; linear_combination -eq
      · refine ⟨0,?_⟩; field_simp; ring
    have next : whole (-(c:ℝ)/D) ∧ whole ((a:ℝ)/D) := by
      apply allIntegral el
      · refine ⟨0,?_⟩; field_simp; ring
      · refine ⟨1,?_⟩; field_simp; linear_combination -eq
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := first; obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := next
    rw [div_eq_iff dn] at hi hj hk hl
    have inv : (D:ℝ)*((i:ℝ)*l-j*k)=1 := by
      apply mul_right_cancel₀ dn
      calc _ = ((l:ℝ)*D)*(i*D)-((j:ℝ)*D)*(k*D) := by ring
           _ = _ := by rw [← hi,← hl,← hj,← hk,eq]; ring
    have invZ : D*(i*l-j*k)=1 := by exact_mod_cast inv
    have unit : IsUnit D := isUnit_iff_exists_inv.mpr ⟨_,invZ⟩
    have Dz : D=1 := (Int.isUnit_iff.mp unit).resolve_right (by omega)
    change (a:ℤ)*d-b*c=1 at Dz; exact_mod_cast (show (a:ℤ)*d=b*c+1 by omega)
  · intro det s t hs ht sum ⟨x,hx⟩ ⟨y,hy⟩
    have realprod : (a:ℝ)*d=(b:ℝ)*c+1 := by exact_mod_cast det
    have detR : (a:ℝ)*d-b*c=1 := by linarith
    change s*a+t*c=(x:ℝ) at hx; change s*b+t*d=(y:ℝ) at hy
    have l : s=((x*(d:ℤ)-y*c:ℤ):ℝ) := by push_cast; linear_combination -s*detR+(d:ℝ)*hx-(c:ℝ)*hy
    have r : t=((a*y-b*x:ℤ):ℝ) := by push_cast; linear_combination -t*detR+(a:ℝ)*hy-(b:ℝ)*hx
    simp only [l,r] at hs ht sum ⊢; norm_cast at hs ht sum ⊢; omega

/-- **The elementary lattice triangles at the corner of an integer square.**
For a square of side N at least one, the number is four times the sum of the totients through
N, less one. The objects counted are unordered pairs of the other vertices, not congruence
classes. There are infinitely many shapes: the triangles with vertices $(0,0)$, $(1,0)$ and $(j,1)$
have distinct longest squared side lengths for $j\ge2$.

Source: P. L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 13, §1.5, pp. 167–168,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=168>.
Infinitely many noncongruent examples are posed as an exercise in Exercise 13.1. The box count
and its proof are derived here. -/
public theorem elementary_corner_triangles_summatory_totient (N : ℕ) (hn : 0 < N) :
    Set.ncard {U : Finset (ℕ × ℕ) | ∃ u v : ℕ × ℕ, U={u,v} ∧
      max (max u.1 u.2) (max v.1 v.2) ≤ N ∧ u.2*v.1<u.1*v.2 ∧ elementaryAtOrigin u v} =
      4*(∑ j∈Icc 1 N,j.totient)-1 ∧
      (∀ j : ℕ, elementaryAtOrigin (1,0) (j,1)) ∧
      StrictMono (fun j : ℕ ↦ max 1 (max ((j+2)^2+1) ((j+1)^2+1))) := by
  classical
  let S := {U : Finset (ℕ × ℕ) | ∃ u v : ℕ × ℕ, U={u,v} ∧
      max (max u.1 u.2) (max v.1 v.2) ≤ N ∧ u.2*v.1<u.1*v.2 ∧ elementaryAtOrigin u v}
  let f (m : Box N) : S := by
    obtain ⟨⟨⟨a,b⟩,c,d⟩,hi,p⟩ := m; change a*d=b*c+1 at p
    have lt : b * c < a * d := by omega
    exact ⟨{(a,b),(c,d)},(a,b),(c,d),rfl,hi,lt,(determinant lt).mpr p⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨u,v⟩,xm⟩ ⟨⟨p,q⟩,ym⟩ e
      have eq : ({u,v}:Finset (ℕ × ℕ))={p,q} := congrArg Subtype.val e
      have xu : u∈({p,q}:Finset _) := eq ▸ (Finset.mem_insert_self ..)
      have xv : v∈({p,q}:Finset _) := eq ▸ (by simp : v∈({u,v}:Finset _))
      simp only [mem_insert,mem_singleton] at xu xv
      have x := xm.2; have y := ym.2; dsimp [pos] at x y
      rcases xu with rfl|rfl <;> rcases xv with rfl|rfl <;> first | rfl | exfalso; nlinarith
    · rintro ⟨v,⟨⟨a,b⟩,⟨c,d⟩,rfl,h,lt,el⟩⟩
      exact ⟨⟨((a,b),(c,d)),h,(determinant lt).mp el⟩,rfl⟩
  refine ⟨?_,fun j ↦ (determinant (a:=1) (b:=0) (c:=j) (d:=1) (by simp)).mpr (by simp),?_⟩
  · change S.ncard=_
    rw [← Nat.card_coe_set_eq,Nat.card_congr (Equiv.ofBijective f bij).symm,boxCard _ hn]
  · intro a b h
    have dim (n : ℕ) : max 1 (max ((n+2)^2+1) ((n+1)^2+1))=(n+2)^2+1 := by
      rw [max_eq_left (show (n+1)^2+1≤(n+2)^2+1 by
          have h := Nat.mul_self_le_mul_self (show n+1≤n+2 by omega); nlinarith),
        max_eq_right (show 1≤(n+2)^2+1 by omega)]
    dsimp only; rw [dim,dim]; nlinarith [Nat.mul_self_lt_mul_self (show a+2<b+2 by omega)]

end
end MetaMathlibExt
