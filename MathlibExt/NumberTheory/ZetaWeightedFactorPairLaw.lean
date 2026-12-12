/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.UnitaryDivisorCount
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.Data.PNat.Prime
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
private abbrev Pair := ℕ+ × ℕ+
private abbrev Cop := {v : Pair // v.1.Coprime v.2}
private def combine (d : ℕ+) (v : Cop) : Pair := (d*v.val.1,d*v.val.2)
private lemma gcdJoin (d : ℕ+) (v : Cop) : (combine d v).1.gcd (combine d v).2=d := by
  apply PNat.eq; change ((d:ℕ)*v.val.1.val).gcd ((d:ℕ)*v.val.2.val)=_; rw [Nat.gcd_mul_left,
    show v.val.1.val.gcd v.val.2.val=1 from PNat.coprime_coe.mpr v.property,mul_one]
private lemma lcmJoin (d : ℕ+) (v : Cop) :
    (combine d v).1.lcm (combine d v).2=d*(v.val.1*v.val.2) := by
  apply PNat.eq; change ((d:ℕ)*v.val.1.val).lcm ((d:ℕ)*v.val.2.val)=_; rw [Nat.lcm_mul_left,
    (PNat.coprime_coe.mpr v.property).lcm_eq_mul]; rfl
private def unpack : ℕ+ × Cop ≃ Pair := by
  apply Equiv.ofBijective (fun p ↦ combine p.1 p.2); constructor
  · rintro ⟨d,u⟩ ⟨e,v⟩ h; have eq := congrArg (fun p : Pair ↦ p.1.gcd p.2) h
    simp only [gcdJoin] at eq; subst e; congr 1; apply Subtype.ext
    exact Prod.ext (mul_left_cancel (congrArg Prod.fst h)) (mul_left_cancel (congrArg Prod.snd h))
  · rintro ⟨a,b⟩; let d := a.gcd b
    let x := PNat.divExact a d; let y := PNat.divExact b d
    have A : d*x=a := PNat.mul_div_exact (PNat.gcd_dvd_left a b)
    have B : d*y=b := PNat.mul_div_exact (PNat.gcd_dvd_right a b)
    have cp : x.Coprime y := by
      apply PNat.coprime_coe.mp; change x.val.gcd y.val=1
      have e : (d:ℕ)*x.val.gcd y.val=(d:ℕ)*1 := by
        rw [← Nat.gcd_mul_left,mul_one]
        exact congrArg₂ Nat.gcd (congrArg Subtype.val A) (congrArg Subtype.val B)
      exact Nat.eq_of_mul_eq_mul_left d.pos e
    exact ⟨(d,⟨(x,y),cp⟩),Prod.ext A B⟩
private def weight (s : ℝ) (n : ℕ+) := ((n:ℕ):ℝ)^(-s)
private def Z (s : ℝ) := ∑' n : ℕ+,weight s n
private lemma wp (s : ℝ) (n : ℕ+) : 0<weight s n := Real.rpow_pos_of_pos (by exact_mod_cast n.pos) _
private lemma wm (s : ℝ) (a b : ℕ+) : weight s (a*b)=weight s a*weight s b := by
  dsimp [weight]; rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
private lemma summ (s : ℝ) (hs : 1 < s) : Summable (weight s) := by
  exact (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).comp_injective
    (f:=fun n : ℕ ↦ (n:ℝ)^(-s)) (i:=fun v : ℕ+ ↦ v.val) Subtype.val_injective
private lemma zpos (s : ℝ) (hs : 1 < s) : 0<Z s :=
  (summ s hs).tsum_pos (fun i ↦ (wp s i).le) 1 (wp _ _)
private lemma zeta (s : ℝ) (hs : 1 < s) : (Z s:ℂ)=riemannZeta s := by
  have H := LSeriesHasSum_one (s:=(s:ℂ)) (by exact hs)
  change HasSum (LSeries.term 1 (s:ℂ)) _ at H
  have a := (hasSum_nat_add_iff' 1).mpr H
  have shift : Z s = ∑' n : ℕ, ((n+1:ℕ):ℝ)^(-s) :=
    tsum_pnat_eq_tsum_succ (f:=fun n : ℕ ↦ (n:ℝ)^(-s))
  rw [shift,Complex.ofReal_tsum]; convert a.tsum_eq using 1
  · apply tsum_congr; intro n; rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero _)]
    simp only [Pi.one_apply,one_div]; rw [Real.rpow_neg (by positivity),Complex.ofReal_inv,
      Complex.ofReal_cpow (by positivity)]; norm_cast
  · simp [LSeries.term]
private abbrev raw (s : ℝ) (v : Pair) := weight s v.1*weight s v.2
private abbrev mass (s : ℝ) (v : Pair) := raw s v/(Z s)^2
private abbrev Csum (s : ℝ) := ∑' v : Cop,raw s v.val
private lemma prodSum {α β : Type*} {f : α → ℝ} {g : β → ℝ} (p : ∀ i, 0 ≤ f i) (q : ∀ j, 0 ≤ g j)
    (hf : Summable f) (hg : Summable g) :
    Summable (fun v : α×β ↦ f v.1*g v.2) ∧ (∑' v : α×β,f v.1*g v.2)=(∑' i,f i)*(∑' j,g j) := by
  have a : Summable (fun i ↦ ‖f i‖) := by simpa only [Real.norm_of_nonneg (p _)] using hf
  have b : Summable (fun i ↦ ‖g i‖) := by simpa only [Real.norm_of_nonneg (q _)] using hg
  exact ⟨summable_mul_of_summable_norm a b,(tsum_mul_tsum_of_summable_norm a b).symm⟩
private lemma rawJoin (s : ℝ) (d : ℕ+) (u : Cop) :
    raw s (combine d u)=weight (2*s) d*raw s u.val := by
  dsimp only [raw,combine]; rw [wm,wm]; have e : weight (2*s) d=weight s d*weight s d := by
    dsimp only [weight]; rw [show -(2*s)= -s + -s by ring,Real.rpow_add (by exact_mod_cast d.pos)]
  rw [e]; ring
private lemma csum (s : ℝ) (hs : 1 < s) : Csum s=(Z s)^2/Z (2*s) := by
  have P := prodSum (fun i ↦ (wp s i).le) (fun i ↦ (wp s i).le) (summ s hs) (summ s hs)
  have H := prodSum (fun i ↦ (wp (2*s) i).le)
    (fun v : Cop ↦ mul_nonneg (wp s v.val.1).le (wp s v.val.2).le)
    (summ (2*s) (by linarith)) (P.1.subtype _)
  have eq := unpack.tsum_eq (raw s)
  change (∑' v : ℕ+ × Cop,raw s (combine v.1 v.2))=_ at eq; simp_rw [rawJoin] at eq
  rw [H.2,P.2] at eq; apply (eq_div_iff (zpos (2*s) (by linarith)).ne').mpr
  change Csum s*Z (2*s)=Z s^2; rw [pow_two,mul_comm]; exact eq
private lemma reducedFactor (n : ℕ+) :
    Nat.card {u : Cop // u.val.1*u.val.2=n}=2^n.val.primeFactors.card := by
  let e : {u : Cop // u.val.1*u.val.2=n} ≃ n.val.unitaryDivisors :=
    { toFun := fun v ↦ ⟨v.val.val.1.val,by
        have eq := congrArg Subtype.val v.property
        change v.val.val.1.val*v.val.val.2.val=n.val at eq
        rw [Nat.mem_unitaryDivisors,← eq,Nat.mul_div_cancel_left _ v.val.val.1.pos]
        exact ⟨dvd_mul_right ..,Nat.mul_ne_zero v.val.val.1.pos.ne' v.val.val.2.pos.ne',
          PNat.coprime_coe.mpr v.val.property⟩⟩
      invFun := fun i ↦ by
        let dv := (Nat.mem_unitaryDivisors.mp i.property).1
        let cp := (Nat.mem_unitaryDivisors.mp i.property).2.2
        have pos := Nat.pos_of_dvd_of_pos dv n.pos
        exact ⟨⟨(⟨i.val,pos⟩,⟨n.val/i.val,Nat.div_pos (Nat.le_of_dvd n.pos dv) pos⟩),
          PNat.coprime_coe.mp cp⟩,
          PNat.eq (Nat.mul_div_cancel' dv)⟩
      left_inv := fun v ↦ by
        apply Subtype.ext; apply Subtype.ext; refine Prod.ext ?_ ?_
        · rfl
        apply PNat.eq
        change n.val/v.val.val.1.val=v.val.val.2.val
        exact (congrArg (fun n : ℕ+ ↦ n.val/v.val.val.1.val) v.property.symm).trans
          (Nat.mul_div_cancel_left _ v.val.val.1.pos)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,card_unitaryDivisors _ n.pos.ne']
private abbrev fiber (d l : ℕ+) := {v : Pair // v.1.gcd v.2=d ∧ v.1.lcm v.2=l}
private lemma number (d l : ℕ+) : Nat.card (fiber d l) =
    if d.val∣l.val then 2^(l.val/d.val).primeFactors.card else 0 := by
  classical
  by_cases dv : d.val∣l.val
  · rw [ite_eq_left dv]; let n := PNat.divExact l d
    have e : d*n=l := PNat.mul_div_exact (PNat.dvd_iff.mpr dv)
    let f (u : {v : Cop // v.val.1*v.val.2=n}) : fiber d l :=
      ⟨combine d u.val,gcdJoin ..,by rw [lcmJoin,u.property,e]⟩
    have bij : Function.Bijective f := by
      constructor
      · intro a b h; apply Subtype.ext
        have eq := unpack.injective
          (show unpack (d,a.val)=unpack (d,b.val) from congrArg Subtype.val h)
        exact congrArg Prod.snd eq
      · rintro ⟨v,h,g⟩; obtain ⟨⟨k,u⟩,eq⟩ := unpack.surjective v
        change combine k u=v at eq; subst v; rw [gcdJoin] at h; subst k; rw [lcmJoin,← e] at g
        exact ⟨⟨u,mul_left_cancel g⟩,rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f bij),reducedFactor]; congr 2
    have eq := congrArg Subtype.val e; change d.val*n.val=l.val at eq
    rw [← eq,Nat.mul_div_cancel_left _ d.pos]
  · rw [ite_eq_right dv]; apply Nat.card_eq_zero.mpr; left; constructor
    intro v; have e : v.val.1.gcd v.val.2 ∣ v.val.1.lcm v.val.2 := PNat.dvd_iff.mpr
        ((Nat.gcd_dvd_left ..).trans (Nat.dvd_lcm_left ..))
    have lift (g L d l : ℕ+) (a : g=d) (b : L=l) (h : g∣L) : d.val∣l.val := by
      subst d; subst l; exact PNat.dvd_iff.mp h
    exact dv (lift _ _ _ _ v.property.1 v.property.2 e)
private lemma joint (s : ℝ) (d l : ℕ+) : (∑' x : fiber d l,mass s x.val)=
    (if d.val∣l.val then (2:ℝ)^(l.val/d.val).primeFactors.card else 0)*weight s (d*l)/(Z s)^2 := by
  have same (v : fiber d l) : mass s v.val=weight s (d*l)/(Z s)^2 := by
    dsimp only [mass,raw]; rw [← wm,← PNat.gcd_mul_lcm,v.property.1,v.property.2]
  simp_rw [same]; rw [tsum_const, nsmul_eq_mul,number]; push_cast; split_ifs <;> ring

/-- **The gcd and lcm law for zeta-weighted factor pairs.**
Give a positive ordered factor pair mass proportional to its product raised to minus s, where
s is real and greater than one. The gcd is independent of the ordered coprime pair obtained
by division. Its mass at d is the negative twice-s power of d divided by zeta at twice s.
At fixed gcd and lcm the multiplicity is two to the number of distinct primes in the quotient,
provided the gcd divides the lcm; otherwise the joint mass vanishes.

Source: P. L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 16 §2, Example 2,
p. 200,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=200>.
The divisor series counts ordered factor pairs. The normalized laws and independence are derived. -/
public theorem zeta_weighted_factor_pair_gcd_lcm_law (s : ℝ) (hs : 1 < s) :
    let Z₁ := (riemannZeta (s:ℂ)).re; let Z₂ := (riemannZeta ((2*s:ℝ):ℂ)).re
    let prob (v : ℕ+ × ℕ+) := ((v.1.val:ℝ)^(-s)*(v.2.val:ℝ)^(-s))/Z₁^2
    let cop := {u : ℕ+ × ℕ+ // u.1.Coprime u.2}
    let row (d : ℕ+) := (d.val:ℝ)^(-(2*s))/Z₂
    let col (u : cop) := Z₂*((u.val.1.val:ℝ)^(-s)*(u.val.2.val:ℝ)^(-s))/Z₁^2
    HasSum prob 1 ∧
    (∃ e : ℕ+ × cop ≃ ℕ+ × ℕ+, ∀ d u,e (d,u)=(d*u.val.1,d*u.val.2) ∧
      (e (d,u)).1.gcd (e (d,u)).2=d) ∧
    (∀ d,(∑' u : cop,prob (d*u.val.1,d*u.val.2))=row d) ∧
    (∀ u : cop,(∑' d : ℕ+,prob (d*u.val.1,d*u.val.2))=col u) ∧
    (∀ (d : ℕ+) (u : cop),prob (d*u.val.1,d*u.val.2)=row d*col u) ∧
    ∀ d l : ℕ+,(∑' v : {x : ℕ+ × ℕ+ // x.1.gcd x.2=d ∧ x.1.lcm x.2=l},prob v.val)=
      (if d.val∣l.val then (2:ℝ)^(l.val/d.val).primeFactors.card else 0)*
        ((d.val:ℝ)*(l.val:ℝ))^(-s)/Z₁^2 := by
  dsimp only; rw [← zeta s hs,← zeta (2*s) (by linarith)]; simp only [Complex.ofReal_re]
  have p := prodSum (fun i ↦ (wp s i).le) (fun i ↦ (wp s i).le) (summ s hs) (summ s hs)
  have norm : HasSum (mass s) 1 := by
    convert p.1.hasSum.div_const ((Z s)^2) using 1
    rw [p.2]; change 1=Z s*Z s/Z s^2; field_simp [(zpos _ hs).ne']
  refine ⟨norm,⟨unpack,fun d u ↦ ⟨rfl,gcdJoin d u⟩⟩,?_,?_,?_,?_⟩
  · intro d; change (∑' u : Cop,raw s (combine d u)/(Z s)^2)=_
    simp_rw [rawJoin]; rw [tsum_div_const,tsum_mul_left]; change weight (2*s) d*Csum s/Z s^2=_
    rw [csum s hs]; dsimp only [weight]; field_simp [(zpos s hs).ne',(zpos (2*s) (by linarith)).ne']
  · intro u; change (∑' d : ℕ+,raw s (combine d u)/(Z s)^2)=_
    simp_rw [rawJoin]; rw [tsum_div_const,tsum_mul_right]; rfl
  · intro d u; change raw s (combine d u)/(Z s)^2=_; rw [rawJoin]; dsimp only [weight,raw]
    field_simp [(zpos (2*s) (by linarith)).ne']
  · intro d l; have h := joint s d l; dsimp only [weight,PNat.mul_coe] at h; push_cast at h; exact h

end
end MetaMathlibExt
