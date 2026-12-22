/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.HilbertSymbol.ProductFormula
public import MathlibExt.NumberTheory.Padics.HilbertSymbol.NormCriterion
public import Mathlib.GroupTheory.QuotientGroup.Basic
import MathlibExt.NumberTheory.Rat.HasseMinkowskiTernary
import Mathlib.Tactic

/-!
# The obstruction sets for norms from ℚ(√−2)

## References

* J. S. Milne, *Class Field Theory*, VII, §§7–8.
-/

namespace Rat
open Finset
open scoped IntermediateField
noncomputable section
private abbrev P := Nat.Primes
private abbrev V := Option P
private def two : P := ⟨2,Nat.prime_two⟩
private def delta : ℚˣ := Units.mk0 (-2) (by norm_num)
private abbrev emb (K : Type*) [Field K] [CharZero K] := Units.map (Rat.castHom K).toMonoidHom
private def hpSign (p : P) (b : ℚˣ) : ℤ :=
  let _pr : Fact p.val.Prime := ⟨p.prop⟩
  padicHilbertSymbol p.val (emb ℚ_[p.val] b) (emb ℚ_[p.val] delta)
private def realSign (b : ℚˣ) := realHilbertSymbol (emb ℝ b) (emb ℝ delta)
private def sign (b : ℚˣ) : V → ℤ := fun v => v.elim (realSign b) (fun p => hpSign p b)
private lemma real_eq (b : ℚˣ) : realSign b = if (b:ℚ) < 0 then -1 else 1 := by
  have vals := realHilbertSymbol.eq_one_or_neg_one (emb ℝ b) (emb ℝ delta)
  have E : realSign b = -1 ↔ (b:ℚ) < 0 := by
    rw [realSign,realHilbertSymbol.eq_neg_one_iff_both_neg]; simp [emb,delta]
  split_ifs with h
  · exact E.mpr h
  · exact vals.resolve_right (mt E.mp h)
private lemma signs (b : ℚˣ) (v : V) : sign b v = 1 ∨ sign b v= -1 := by
  cases v with
  | none => exact realHilbertSymbol.eq_one_or_neg_one ..
  | some p => let _pr : Fact p.val.Prime := ⟨p.prop⟩; exact padicHilbertSymbol.eq_one_or_neg_one ..
private lemma smul (a b : ℚˣ) (v : V) : sign (a*b) v = sign a v*sign b v := by
  cases v with
  | none =>
    change realSign _ = _; simp only [sign,Option.elim,real_eq,Units.val_mul]
    rcases lt_or_gt_of_ne a.ne_zero with ha|ha <;> rcases lt_or_gt_of_ne b.ne_zero with hb|hb <;>
      simp [ha,hb,ha.not_gt,hb.not_gt,mul_neg_iff]
  | some p =>
    let _pr : Fact p.val.Prime := ⟨p.prop⟩
    change padicHilbertSymbol p.val (emb ℚ_[p.val] (a*b)) _ = _
    rw [map_mul,padicHilbertSymbol.mul_left]; rfl
private lemma oddSign (p : P) (h2 : p.val ≠ 2) (b : ℚˣ) : hpSign p b =
    if (p.val % 8 = 5 ∨ p.val % 8 = 7) then (-1 : ℤ) ^ (padicValRat p.val b).natAbs else 1 := by
  let _pr : Fact p.val.Prime := ⟨p.prop⟩; let n := p.val
  let B := emb ℚ_[n] b; let v := (B:ℚ_[n]).valuation
  have pn : (n:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have nn : (n:ℚ_[n]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have vu : ‖(B:ℚ_[n])*(n:ℚ_[n]) ^ (-v)‖=1 := by
    rw [norm_mul,norm_zpow,Padic.norm_p,inv_zpow',
      Padic.norm_eq_zpow_neg_valuation B.ne_zero,←zpow_add₀ pn]; simp [v]
  let u := PadicInt.mkUnits vu
  have eu : (B:ℚ_[n]) = (n:ℚ_[n]) ^ v*((u:ℤ_[n]):ℚ_[n]) := by
    rw [PadicInt.mkUnits_eq vu,zpow_neg]; field_simp [zpow_ne_zero v nn]
  have uu : IsUnit (-2:ℤ_[n]) := by
    apply IsUnit.neg; apply PadicInt.isUnit_iff.mpr
    exact (PadicInt.norm_natCast_eq_one_iff (p := n) (n := 2)).mpr
      ((Nat.coprime_primes p.prop Nat.prime_two).mpr h2)
  have ed : ((emb ℚ_[n] delta):ℚ_[n]) = (n:ℚ_[n]) ^ (0:ℤ)*((uu.unit:ℤ_[n]):ℚ_[n]) := by
    simp [emb,delta,IsUnit.unit_spec]; norm_cast
  have vv : v = padicValRat n b := Padic.valuation_ratCast _
  have ls : legendreSym n (PadicInt.toZMod (uu.unit:ℤ_[n])).val = legendreSym n (-2) := by
    simp only [legendreSym, Int.cast_natCast,ZMod.natCast_zmod_val,IsUnit.unit_spec,
      map_neg,map_ofNat,Int.cast_neg,Int.cast_ofNat]
  have h := padicHilbertSymbol.eq_formula_of_ne_two h2 B (emb ℚ_[n] delta) v 0 u uu.unit eu ed
  rw [ls,vv] at h; simp only [mul_zero,zero_mul,Int.natAbs_zero,pow_zero,one_mul] at h
  have l2 : legendreSym n (-2) = if n % 8 = 5 ∨ n % 8 = 7 then -1 else 1 := by
    rw [show (-2:ℤ)= -1*2 by norm_num,legendreSym.mul,
      legendreSym.at_neg_one h2,legendreSym.at_two h2,
      ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈_nat_eq_if_mod_eight]
    have odd := p.prop.eq_two_or_odd.resolve_left h2
    dsimp [n] at *; split_ifs <;> norm_num <;> omega
  change hpSign p b = (if n % 8 = 5 ∨ n % 8 = 7 then (-1:ℤ) ^ (padicValRat n b).natAbs else 1)
  rw [show hpSign p b = _ from h,l2]; split <;> simp
private def bad (b : ℚˣ) : Finset P := (hilbertSymbol_product_formula b delta).1.toFinset
private lemma bad_mem (p : P) (b : ℚˣ) : p∈bad b ↔ hpSign p b ≠ 1 := Set.Finite.mem_toFinset _
private def obs (b : ℚˣ) : Finset V := (bad b).image some ∪ if (b:ℚ) < 0 then {none} else ∅
private lemma omem (b : ℚˣ) (p : V) : p∈obs b ↔ sign b p= -1 := by
  cases p with
  | none => change _ ↔ realSign b= -1; rw [real_eq]; by_cases h : (b:ℚ) < 0 <;> simp [obs,h]
  | some p =>
    have e := signs b (some p); change hpSign p b = 1 ∨ hpSign p b= -1 at e
    rcases e with e|e <;> by_cases h : (b:ℚ) < 0 <;> simp [obs,h,bad_mem,e,sign]
private lemma evenObs (b : ℚˣ) : Even (obs b).card := by
  have pf := (hilbertSymbol_product_formula b delta).2
  change realSign b * ∏ᶠ p : P, hpSign p b = 1 at pf
  have ss : Function.mulSupport (fun p => hpSign p b) ⊆ (bad b : Set P) :=
    fun p h => (bad_mem p b).mpr h
  rw [finprod_eq_prod_of_mulSupport_subset _ ss] at pf
  have prod : ∏ p ∈ bad b, hpSign p b = (-1:ℤ) ^ (bad b).card := by
    rw [←prod_const]; apply prod_congr rfl; intro p hp
    exact (signs b (some p)).resolve_left ((bad_mem ..).mp hp)
  rw [prod,real_eq] at pf
  have cin := Finset.card_image_of_injective (bad b) (Option.some_injective (α := P))
  by_cases h : (b:ℚ) < 0
  · rw [obs,ite_eq_left h,union_singleton,card_insert_of_notMem (by simp),cin]
    apply (neg_one_pow_eq_one_iff_even (by decide : (-1:ℤ) ≠ 1)).mp
    simpa only [ite_eq_left h,pow_succ,mul_comm] using pf
  · rw [obs,ite_eq_right h,union_empty,cin]
    exact (neg_one_pow_eq_one_iff_even (by decide : (-1:ℤ) ≠ 1)).mp
      (by simpa only [ite_eq_right h,one_mul] using pf)
private lemma localSol (b : ℚˣ) (p : P) :
    let _pr : Fact p.val.Prime := ⟨p.prop⟩
    hpSign p b = 1 ↔ ∃ x y : ℚ_[p.val], ((b:ℚ):ℚ_[p.val]) = x ^ 2+2*y ^ 2 := by
  let _pr : Fact p.val.Prime := ⟨p.prop⟩
  change hilbertSymbol ℚ_[p.val] (emb ℚ_[p.val] b) (emb ℚ_[p.val] delta) = 1 ↔ _
  rw [hilbertSymbol.eq_one_iff_exists_eq_sq_sub_mul_sq (by norm_num)]; simp [emb,delta]
private lemma global (b : ℚˣ) : obs b=∅ ↔ ∃ x y : ℚ, (b:ℚ) = x ^ 2+2*y ^ 2 := by
  constructor
  · intro e
    have no (v : V) : sign b v = 1 := (signs b v).resolve_right (by
      intro h; simpa [e] using (omem b v).mpr h)
    have pos : 0 < (b:ℚ) := by
      have := no none; change realSign b = 1 at this; rw [real_eq] at this
      split at this <;> first | contradiction | exact lt_of_le_of_ne (by linarith) b.ne_zero.symm
    have R : ∃ x y z : ℝ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧ (1:ℝ)*x ^ 2+2*y ^ 2+(-(b:ℚ):ℝ)*z ^ 2 = 0 :=
      ⟨Real.sqrt (b:ℚ),0,1,by simp,
        by simp [Real.sq_sqrt (show 0≤((b:ℚ):ℝ) by exact_mod_cast pos.le)]⟩
    obtain ⟨x,y,z,nz,eq⟩ := Rat.exists_ternary_eq_zero_of_forall_local
      (a:=1) (b:=2) (c:= -(b:ℚ)) (by norm_num) (by norm_num) (neg_ne_zero.mpr b.ne_zero)
      (by simpa using R) (by
        intro p hp; obtain ⟨x,y,e⟩ := (localSol b ⟨p,hp.out⟩).mp (no (some ⟨p,hp.out⟩))
        exact ⟨x,y,1,by simp,by push_cast; linear_combination -e⟩)
    have zh : z ≠ 0 := by
      rintro rfl; apply nz; refine ⟨?_,?_,rfl⟩ <;> nlinarith [sq_nonneg x,sq_nonneg y]
    refine ⟨x/z,y/z,?_⟩; field_simp; linear_combination -eq
  · rintro ⟨x,y,e⟩; apply eq_empty_iff_forall_notMem.mpr; intro v hv; have h := (omem b v).mp hv
    cases v with
    | none =>
      change realSign b= -1 at h
      rw [real_eq,ite_eq_right (by nlinarith [sq_nonneg x,sq_nonneg y]: ¬(b:ℚ) < 0)] at h
      contradiction
    | some p =>
      let _pr : Fact p.val.Prime := ⟨p.prop⟩
      have h1 := (localSol b p).mpr ⟨x,y,by exact_mod_cast e⟩
      change hpSign p b= -1 at h; omega
private abbrev allowed (v : V) := ∀ p : P, v = some p → p.val = 2 ∨ p.val % 8 = 5 ∨ p.val % 8 = 7
private abbrev EvenPlaces := {s : Finset V // Even s.card ∧ ∀ v∈s, allowed v}
private def mapObs (b : ℚˣ) : EvenPlaces := ⟨obs b,evenObs b,by
  rintro _ hv p rfl; by_contra! h
  have bad := (omem b (some p)).mp hv; change hpSign p b= -1 at bad
  rw [oddSign p h.1 b,ite_eq_right (not_or.mpr h.2)] at bad; contradiction⟩
private def pu (p : P) : ℚˣ := Units.mk0 (p.val:ℚ) (by exact_mod_cast p.prop.ne_zero)
private lemma puval (p q : P) : padicValRat p.val (pu q) = if p = q then 1 else 0 := by
  split_ifs with h
  · subst q; exact padicValRat.self p.prop.one_lt
  · have nd : ¬p.val ∣ q.val := fun d =>
      h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp d))
    change padicValRat p.val (q.val:ℚ) = 0
    rw [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd nd]; rfl
private def rep (s : Finset V) : ℚˣ := (if none ∈ s then -1 else 1) *
  ∏ p ∈ (s.erase (some two)).eraseNone, pu p
private lemma rep_eq (s : Finset V) :
    rep s = (if none∈s then -1 else 1)* ∏ p ∈ (s.erase (some two)).eraseNone, pu p := rfl
private lemma vals (p : P) (s : Finset P) :
    padicValRat p.val (∏ q ∈ s,pu q:ℚˣ) = if p∈s then 1 else 0 := by
  let _pr : Fact p.val.Prime := ⟨p.prop⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    rw [prod_insert hq,Units.val_mul,padicValRat.mul (pu q).ne_zero (∏ i ∈ S,pu i).ne_zero,puval,ih]
    by_cases ep : p = q <;> by_cases h : p∈S <;> simp_all
private lemma outside (s : EvenPlaces) (v : V) (hn : v ≠ some two) :
    v∈obs (rep s.val) ↔ v∈s.val := by
  let t := (s.val.erase (some two)).eraseNone
  have prodpos : (0:ℚ)< ↑(∏ p ∈ t,pu p : ℚˣ) := by
    change 0 < Units.coeHom ℚ (∏ p ∈ t,pu p); rw [map_prod]
    exact Finset.prod_pos (fun i _ => by change (0:ℚ) < (i.val:ℚ); exact_mod_cast i.prop.pos)
  have rr := rep_eq s.val
  rw [omem]; cases v with
  | none =>
    change realSign _= -1 ↔ _; rw [real_eq,rr]
    change (if (((if none∈s.val then -1 else 1:ℚˣ) : ℚ)*
        ↑(∏ p ∈ t,pu p : ℚˣ)) < 0 then _ else _) = -1 ↔ _
    by_cases h : none∈s.val <;>
       simp only [h,ite_true,ite_false,Units.val_neg,Units.val_one,
        neg_one_mul,one_mul,neg_lt_zero,ite_eq_left prodpos,ite_eq_right prodpos.not_gt]; decide
  | some p =>
    have h2 : p.val ≠ 2 := fun h => hn (congrArg some (Subtype.ext h))
    change hpSign p _= -1 ↔ _; rw [oddSign p h2,rr]
    let _pr : Fact p.val.Prime := ⟨p.prop⟩
    have prodv := vals p t
    have mask (d : ℚˣ) :
        padicValRat p.val (((if none ∈ s.val then -1 else 1 : ℚˣ)*d):ℚˣ) = padicValRat p.val d := by
      split_ifs <;> simp
    rw [mask,prodv]; by_cases hv : some p∈s.val
    · have hal := s.2.2 _ hv p rfl
      have mem : p∈t := by simpa [t,hn] using hv
      simp [ite_eq_left (hal.resolve_left h2),mem,hv]
    · have non : p∉t := by simpa [t,hn] using hv
      simp [non,hv]
private lemma surObs (s : EvenPlaces) : obs (rep s.val) = s.val := by
  let t := obs (rep s.val); let i := some two
  have off (v : V) (h : v ≠ i) : v∈t ↔ v∈s.val := outside s v h
  have er : t.erase i = s.val.erase i := by
    ext v; by_cases h : v = i <;> simp [h,off,Finset.mem_erase]
  have tE := evenObs (rep s.val); have sE := s.2.1
  change Even t.card at tE; have C := congrArg Finset.card er
  change t = s.val
  ext v; by_cases e : v = i
  · subst v; by_cases a : i∈t <;> by_cases b : i∈s.val
    · exact iff_of_true a b
    · rw [Finset.card_erase_of_mem a,Finset.erase_eq_of_notMem b] at C
      have := Finset.card_pos.mpr ⟨i,a⟩; rw [Nat.even_iff] at tE sE; omega
    · rw [Finset.card_erase_of_mem b,Finset.erase_eq_of_notMem a] at C
      have := Finset.card_pos.mpr ⟨i,b⟩; rw [Nat.even_iff] at tE sE; omega
    · exact iff_of_false a b
  · exact off _ e
private abbrev normRange {L : Type*} [Field L] [Algebra ℚ L] (x : L) :=
  (Units.map (@Algebra.norm ℚ ℚ⟮x⟯ _ _ ℚ⟮x⟯.algebra')).range
private lemma eqNorm {L : Type*} [Field L] [Algebra ℚ L] (x : L) (h : x ^ 2 = -2) (b : ℚˣ) :
    b∈normRange x ↔ obs b=∅ := by
  rw [global,←show (hilbertSymbol ℚ b delta = 1 ↔ ∃ x y : ℚ, (b:ℚ) = x ^ 2+2*y ^ 2) by
    rw [hilbertSymbol.eq_one_iff_exists_eq_sq_sub_mul_sq (by norm_num)]; simp [delta]]
  rw [hilbertSymbol.eq_one_iff_exists_norm_eq (by norm_num) b delta (β := x)
    (by simpa [delta] using h)]
  constructor <;> rintro ⟨u,hu⟩
  · exact ⟨u,by simpa only [Units.coe_map] using congrArg Units.val hu⟩
  · exact ⟨u,Units.ext (by simpa only [Units.coe_map] using hu)⟩
private lemma sameObs {L : Type*} [Field L] [Algebra ℚ L] (x : L) (h : x ^ 2 = -2) (a b : ℚˣ) :
    QuotientGroup.mk (s := normRange x) a = QuotientGroup.mk b ↔ obs a = obs b := by
  rw [QuotientGroup.eq_iff_div_mem,eqNorm x h,eq_empty_iff_forall_notMem,Finset.ext_iff]
  have E v : sign (a/b) v * sign b v = sign a v := by rw [←smul,div_mul_cancel]
  constructor
  · intro hn v; specialize hn v; rw [omem] at hn; have pos := (signs (a/b) v).resolve_right hn
    have eq : sign b v = sign a v := by simpa only [pos,one_mul] using E v
    rw [omem,omem,eq]
  · intro eq v hv; specialize eq v; rw [omem,omem] at eq; rw [omem] at hv
    have e := E v; rcases signs b v with b1|b1 <;> rcases signs a v with a1|a1 <;> simp_all

/-- **Rationals modulo norms from $\mathbb Q(\sqrt{-2})$ match finite even sets of places.**
The class of $b\in\mathbb Q^\times$ modulo norms is determined by the set of places $v$ where $b$ is
not of the form $a^2+2c^2$ in $\mathbb Q_v$; this set is finite of even size. Infinity records the
sign, and among odd primes only those congruent to 5 or 7 modulo 8 can obstruct, precisely at an odd
valuation. The dyadic bit is forced by even cardinality. The inverse chooses the signed product of
the odd primes in the set. Multiplication toggles the bits.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
version 4.03, VII, Theorem 7.1 and Theorem 8.1(b), pp. 219–223. The full obstruction quotient
and inverse representatives in this particular quadratic field are derived here. -/
public theorem minus_two_norm_obstructions_even_place_sets {L : Type*} [Field L] [Algebra ℚ L]
    (x : L) (hx : x ^ 2 = -2) :
    let N := (Units.map (@Algebra.norm ℚ ℚ⟮x⟯ _ _ ℚ⟮x⟯.algebra')).range
    let T := {s : Finset (Option Nat.Primes) // Even s.card ∧ ∀ v∈s, ∀ p : Nat.Primes,
      v = some p → p.val = 2 ∨ p.val % 8 = 5 ∨ p.val % 8 = 7}
    ∃ e : (ℚˣ ⧸ N) ≃ T,
      (∀ b : ℚˣ, none∈(e (QuotientGroup.mk b)).val ↔ (b:ℚ) < 0) ∧
      (∀ b : ℚˣ, ∀ p : Nat.Primes, let _pr : Fact p.val.Prime := ⟨p.prop⟩
        some p∈(e (QuotientGroup.mk b)).val ↔
          ¬∃ a c : ℚ_[p.val], ((b:ℚ):ℚ_[p.val]) = a ^ 2+2*c ^ 2) ∧
      (∀ b : ℚˣ, ∀ p : Nat.Primes, p.val ≠ 2 → (some p ∈ (e (QuotientGroup.mk b)).val ↔
        (p.val % 8 = 5 ∨ p.val % 8 = 7) ∧ ¬Even (padicValRat p.val b))) ∧
      (∀ s : T, e.symm s = QuotientGroup.mk ((if none∈s.val then -1 else 1 : ℚˣ) *
        ∏ p ∈ (s.val.erase (some (⟨2,Nat.prime_two⟩ : Nat.Primes))).eraseNone,
          Units.mk0 (p.val:ℚ) (by exact_mod_cast p.prop.ne_zero))) ∧
      ∀ a b : ℚˣ, (e (QuotientGroup.mk (a*b))).val=
        symmDiff (e (QuotientGroup.mk a)).val (e (QuotientGroup.mk b)).val := by
  intro N T
  let g (q : ℚˣ ⧸ N) : T := mapObs q.out
  have mk (a : ℚˣ) : g (QuotientGroup.mk a) = mapObs a :=
    Subtype.ext ((sameObs x hx ..).mp (Quotient.out_eq _))
  let e : (ℚˣ ⧸ N) ≃ T := {
    toFun := g
    invFun := fun s => QuotientGroup.mk (rep s.val)
    left_inv := fun q => ((sameObs x hx ..).mpr (surObs (g q))).trans (Quotient.out_eq q)
    right_inv := fun s => (mk _).trans (Subtype.ext (surObs s)) }
  have ev (a : ℚˣ) : (e (QuotientGroup.mk a)).val = obs a := congrArg Subtype.val (mk a)
  refine ⟨e,?_,?_,?_,fun s => congrArg QuotientGroup.mk (rep_eq s.val),?_⟩
  · intro b; rw [ev,omem]; change realSign b= -1 ↔ _; rw [real_eq]; split <;> simp_all
  · intro b p; let _pr : Fact p.val.Prime := ⟨p.prop⟩
    rw [ev,omem]; change hpSign p b = -1 ↔ ¬∃ u v : ℚ_[p.val], ((b:ℚ):ℚ_[p.val]) = u ^ 2+2*v ^ 2
    have loc := localSol b p; dsimp only at loc; rw [←loc]; have H := signs b (some p)
    rcases H with H|H <;> change hpSign p b = _ at H <;> simp [H]
  · intro b p hp; rw [ev,omem]; change hpSign p b= -1 ↔ _
    rw [oddSign p hp]; split_ifs with h
    · rw [and_iff_right h,←Int.natAbs_even]
      exact neg_one_pow_eq_neg_one_iff_odd (by decide : (-1:ℤ) ≠ 1) |>.trans
        (Nat.not_even_iff_odd.symm)
    · simp [h]
  · intro a b; rw [ev,ev,ev]; ext v
    rw [Finset.mem_symmDiff,omem,smul]; simp only [omem]
    rcases signs a v with ha|ha <;> rcases signs b v with hb|hb <;>
      simp [ha,hb]
end
end Rat
