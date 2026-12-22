/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import MathlibExt.NumberTheory.GeneralizedTau
public import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ElevenAdicDigit
open PowerSeries Finset Filter
open scoped BigOperators
private abbrev R := ZMod 121
public local instance primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
private def b (n : ℕ) : ℤ := (![0,1,-5,15,-30,42,-42,30,-15,5,-1] : Fin 11 → ℤ) ⟨n%11, by omega⟩
private lemma per (k : ℕ) : b (k+11)=b k := by simp [b]
private lemma invB (k : ℕ) : (b k:ZMod 11)=(k:ZMod 11)⁻¹ := by
  have e : b k = b ((k:ZMod 11).val) := by simp [b]
  rw [e]; exact (by decide +kernel : ∀ t : ZMod 11,(b t.val : ZMod 11)=t⁻¹) _
private noncomputable def L : ℤ⟦X⟧ := PowerSeries.mk b
private def bin {A : Type*} [CommRing A] (x : A) :=
  x-5*x^2+15*x^3-30*x^4+42*x^5-42*x^6+30*x^7-15*x^8+5*x^9-x^10
private lemma geom : (1-(X:ℤ⟦X⟧)^11)*L=bin X := by
  ext n; rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul',L,coeff_mk]; unfold bin
  simp only [map_add, map_sub,coeff_ofNat_mul,coeff_X_pow,coeff_X,coeff_mk]
  by_cases hn : n<11
  · interval_cases n <;> decide +kernel
  · have e : b (n-11)=b n := by
      simpa [Nat.sub_add_cancel (by omega : 11≤n)] using per (n-11) |>.symm
    rw [ite_eq_left (by omega : 11≤n), e, sub_self]
    split_ifs <;> omega
private lemma factor : (1-(X:ℤ⟦X⟧))^11=(1-X^11)*(1-11*L) := by
  have h : (1-(X:ℤ⟦X⟧))^11=1-X^11-11*bin X := by unfold bin; ring
  rw [h,←geom]; ring
private noncomputable abbrev red := PowerSeries.map (Int.castRingHom R)
private noncomputable def P (s : Finset ℕ) : ℤ⟦X⟧ := ∏ k ∈ s, (1-X^(k+1))
private noncomputable def A (s : Finset ℕ) := expand 11 (by decide) (P s)
private noncomputable def U (s : Finset ℕ) := ∑ k ∈ s, expand (k+1) (by omega) L
private lemma finiteFactor (s : Finset ℕ) : red (P s)^11 = red (A s)*(1-11*red (U s)) := by
  classical
  have z : (121 : R⟦X⟧)=0 := by
    have e : (121:R)=0 := by decide +kernel
    simpa only [map_ofNat,map_zero] using congrArg (PowerSeries.C (R:=R)) e
  induction s using Finset.induction_on with
  | empty => simp [P,A,U]
  | insert i s hi ih =>
    have h := congrArg (expand (i+1) (Nat.succ_ne_zero i)) factor
    have h' : (1-(X:ℤ⟦X⟧)^(i+1))^11=(1-(X^11)^(i+1))*(1-11*expand (i+1) (by omega) L) := by
      simpa only [map_pow,map_sub,map_mul,map_one,expand_X,map_ofNat,←pow_mul,
        Nat.mul_comm 11] using h
    have e₁ : P (insert i s)=(1-X^(i+1))*P s := by simp [P,hi]
    have e₂ : A (insert i s)=(1-(X^11)^(i+1))*A s := by simp [A,e₁,expand_X]
    have e₃ : U (insert i s)=expand (i+1) (by omega) L+U s := by simp [U,hi]
    rw [e₁,e₂,e₃,map_mul,mul_pow,←map_pow,h',map_mul,ih]
    simp only [map_one,map_ofNat,map_sub,map_mul,map_add,map_pow]
    linear_combination
      (1-(red X^11)^(i+1))*(red (A s))*(red (expand (i+1) (by omega) L))*(red (U s))*z

private def hInt (n : ℕ) := ∑ d ∈ n.divisors, b (n/d)
private noncomputable def H : ℤ⟦X⟧ := PowerSeries.mk hInt
private lemma sumCoeff (n : ℕ) (s : Finset ℕ) (hs : range n ⊆ s) : coeff n (U s)=hInt n := by
  classical
  simp only [U,map_sum,coeff_expand,L,coeff_mk]
  by_cases hn : n=0
  · subst n; simp [hInt,show b 0=0 by decide]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun d _ => d+1) (fun d _ => d-1) ?_ ?_ ?_ ?_ ?_
  · intro d hd; exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2,hn⟩
  · intro d hd; have h := Nat.mem_divisors.mp hd
    have hd0 := Nat.pos_of_mem_divisors hd; have hd1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h.1
    exact Finset.mem_filter.mpr ⟨hs (mem_range.mpr (by omega)),
      by simpa [Nat.sub_add_cancel hd0] using h.1⟩
  · intro d hd; omega
  · intro d hd; have h := Nat.pos_of_mem_divisors hd; omega
  · intro d hd; rfl
private def Agree {A : Type*} [CommRing A] (n : ℕ) (f g : A⟦X⟧) :=
  ∀ i ≤ n, coeff i f = coeff i g
private lemma mulA {S : Type*} [CommRing S] {n : ℕ} {a b c d : S⟦X⟧} (u : Agree n a b)
    (v : Agree n c d) : Agree n (a*c) (b*d) := by
  intro j hj; rw [coeff_mul,coeff_mul]; apply Finset.sum_congr rfl
  intro ij h; have t := Finset.mem_antidiagonal.mp h
  rw [u ij.1 (by omega),v ij.2 (by omega)]
private lemma powA {S : Type*} [CommRing S] {n : ℕ} {a b : S⟦X⟧} (u : Agree n a b) (k : ℕ) :
    Agree n (a^k) (b^k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih => simpa only [pow_succ] using mulA ih u
private lemma expandA {n : ℕ} {a b : ℤ⟦X⟧} (u : Agree n a b) :
    Agree n (expand 11 (by decide) a) (expand 11 (by decide) b) := by
  intro i hi; simp only [coeff_expand]; split_ifs
  · exact u _ ((Nat.div_le_self ..).trans hi)
  · rfl
private lemma redA {n : ℕ} {a b : ℤ⟦X⟧} (u : Agree n a b) : Agree n (red a) (red b) :=
  fun i hi => congrArg (Int.castRingHom R) (u i hi)
private noncomputable abbrev E := qEulerProduct 1
private noncomputable abbrev Q := qEulerProduct 11
private lemma limitFactor : red E^11=red Q*(1-11*red H) := by
  ext n
  have hn (j : ℕ) : ∀ᶠ s : Finset ℕ in atTop, coeff j (P s)=coeff j E := by
    unfold E; rw [qEulerProduct_one]; exact coeff_prod_one_sub_X_pow_eventually_eq ℤ j
  have alln : ∀ᶠ s : Finset ℕ in atTop, ∀ j ∈ range (n+1), coeff j (P s)=coeff j E :=
    (Finset.eventually_all _).mpr fun j _ => hn j
  obtain ⟨s,h,hr⟩ := (alln.and (eventually_ge_atTop (range n))).exists
  have u : Agree n (P s) E := fun i hi => h i (mem_range.mpr (by omega))
  have w : Agree n (A s) Q := by
    unfold Q; rw [qEulerProduct_eq_expand 11 (by decide),←qEulerProduct_one]; exact expandA u
  have v : Agree n (U s) H := by
    intro i hi; rw [H,coeff_mk]; exact sumCoeff _ _ ((range_mono hi).trans hr)
  have t : Agree n (1-11*red (U s)) (1-11*red H) := by
    intro i hi; simp only [map_sub,coeff_ofNat_mul]; rw [redA v i hi]
  exact ((powA (redA u) 11) n le_rfl).symm.trans ((congrArg (coeff n) (finiteFactor s)).trans
    (mulA (redA w) t n le_rfl))
private noncomputable abbrev D := (X:ℤ⟦X⟧)*E^24
private noncomputable abbrev F := (X:ℤ⟦X⟧)*E^2*Q^2
private lemma correction : red D=red F-22*red F*red H := by
  have z : (121:R⟦X⟧)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (PowerSeries.C (R:=R)) (by decide : (121:R)=0)
  change red (X*E^24)=_
  simp only [F,map_mul,map_pow]; rw [show (24:ℕ)=2+11*2 by decide,pow_add,pow_mul,limitFactor]
  linear_combination (red X)*(red E)^2*(red Q)^2*(red H)^2*z

private lemma multiple (n : ℕ) : (121:ℤ) ∣ coeff n D - coeff n F + 22 * coeff n (F*H) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 121).mp
  have e := congrArg (coeff n) correction
  rw [mul_assoc,←map_mul,map_sub,coeff_ofNat_mul] at e
  simp only [red,coeff_map,Int.coe_castRingHom] at e
  push_cast; linear_combination e
private noncomputable abbrev mod11 := PowerSeries.map (Int.castRingHom (ZMod 11))
private lemma harmonic : mod11 H=PowerSeries.mk fun n => ∑ d ∈ n.divisors, (d:ZMod 11)⁻¹ := by
  ext n; simp only [mod11,coeff_map,H,coeff_mk,Int.coe_castRingHom,hInt,Int.cast_sum,invB]
  exact Nat.sum_div_divisors n (fun d => (d:ZMod 11)⁻¹)
private lemma digit (n : ℕ) :
    (11:ℤ) ∣ coeff n D - coeff n F ∧
    (((coeff n D-coeff n F)/11:ℤ):ZMod 11)= -2*coeff n (mod11 F *
      PowerSeries.mk fun m => ∑ d ∈ m.divisors,(d:ZMod 11)⁻¹) := by
  obtain ⟨q,hq⟩ := multiple n
  have eq : coeff n D-coeff n F=11*(11*q-2*coeff n (F*H)) := by linarith
  refine ⟨⟨_,eq⟩,?_⟩
  rw [eq,Int.mul_ediv_cancel_left _ (by decide : (11:ℤ)≠0),←harmonic,←map_mul]
  push_cast; rw [show (11:ZMod 11)=0 by decide, zero_mul,zero_sub,neg_mul]; rfl
private abbrev T := ℤ × ℤ × ℤ
private noncomputable def three (f : ℤ⟦X⟧) : T := (coeff 0 f,coeff 1 f,coeff 2 f)
private def conv (a b : T) : T := (a.1*b.1,a.1*b.2.1+a.2.1*b.1,
  a.1*b.2.2+a.2.1*b.2.1+a.2.2*b.1)
private lemma triMul (f g : ℤ⟦X⟧) : three (f*g)=conv (three f) (three g) := by
  have e₀ : antidiagonal (0:ℕ)={(0,0)} := by decide +kernel
  have e₁ : antidiagonal (1:ℕ)={(0,1),(1,0)} := by decide +kernel
  have e₂ : antidiagonal (2:ℕ)={(0,2),(1,1),(2,0)} := by decide +kernel
  simp [three,conv,coeff_mul,e₀,e₁,e₂,add_assoc]
private def powers (a : T) : ℕ → T | 0 => (1,0,0) | k+1 => conv (powers a k) a
private lemma triPow (f : ℤ⟦X⟧) (k : ℕ) : three (f^k)=powers (three f) k := by
  induction k with
  | zero => simp [three,powers,coeff_one]
  | succ k ih => rw [pow_succ,triMul,ih]; rfl
private lemma triE : three E=(1,-1,-1) := by
  simp only [three,E,qEulerProduct_one,coeff_zero_eq_constantCoeff_apply,
    constantCoeff_pentagonalSeries_int,coeff_pentagonalSeries_one,coeff_pentagonalSeries_two]
private lemma triQ : three Q=(1,0,0) := by
  simp [three,Q,qEulerProduct_eq_expand 11 (by decide),coeff_expand,
    coeff_zero_eq_constantCoeff_apply,constantCoeff_pentagonalSeries_int]
private lemma low : coeff 2 D-coeff 2 F= -22 ∧ coeff 3 D-coeff 3 F=253 := by
  have h := triPow E 24
  have j := triMul (E^2) (Q^2)
  rw [triE] at h; rw [triPow,triPow,triE,triQ] at j
  change three (E^24)=(1,-24,252) at h
  change three (E^2*Q^2)=(1,-2,-1) at j
  change coeff 2 (X*E^24)-coeff 2 (X*E^2*Q^2)=_ ∧ coeff 3 (X*E^24)-coeff 3 (X*E^2*Q^2)=_
  rw [mul_assoc,coeff_succ_X_mul,coeff_succ_X_mul,coeff_succ_X_mul,coeff_succ_X_mul]
  constructor
  · have h₁ : coeff 1 (E^24) = -24 := congrArg (fun x : T => x.2.1) h
    have j₁ : coeff 1 (E^2*Q^2) = -2 := congrArg (fun x : T => x.2.1) j
    rw [h₁,j₁]; decide
  · have h₂ : coeff 2 (E^24) = 252 := congrArg (fun x : T => x.2.2) h
    have j₂ : coeff 2 (E^2*Q^2) = -1 := congrArg (fun x : T => x.2.2) j
    rw [h₂,j₂]; decide
end ElevenAdicDigit
open ElevenAdicDigit PowerSeries
attribute [local instance] ElevenAdicDigit.primeEleven

/-- **The first eleven-adic digit between Delta and the level-eleven newform.**
Take as inputs the integral expansions D=qE(q)²⁴ of the normalized discriminant form and
F=qE(q)²E(q¹¹)² of the normalized weight-two newform of level eleven, where E is Euler’s
product. Their coefficients agree modulo eleven; the differences at indices two and three
are −22 and 253, so their common congruence modulus is exactly eleven. After dividing D−F by
eleven, its reduction is −2FH: the coefficient of index n in H is the sum of the inverses
modulo eleven of the divisors of n prime to eleven. The constant coefficient in H is zero.
For a normalized eigenform the good-prime coefficients are its Hecke eigenvalues. With trivial
character, assume the determinant restricts the weight to 2 modulo 10 and that weight two is
absent at level one. Between two and twelve this leaves only weight twelve at level one.

Source: K. Ribet and W. Stein, *Lectures on Serre’s conjectures*, [§1.1, pp. 5–7](https://wstein.org/papers/serre/ribet-stein.pdf#page=9),
[§2.2.4, p. 27](https://wstein.org/papers/serre/ribet-stein.pdf#page=31) and §3.1.
The level-eleven eta-product identification is an input; the first correction is calculated here. -/
public theorem the_first_eleven_adic_digit_between_delta_and_the_level_eleven_newform :
    let D := (X:ℤ⟦X⟧)*(qEulerProduct 1)^24
    let F := (X:ℤ⟦X⟧)*(qEulerProduct 1)^2*(qEulerProduct 11)^2
    let H : (ZMod 11)⟦X⟧ := PowerSeries.mk fun n => ∑ d ∈ n.divisors, (d:ZMod 11)⁻¹
    (∀ n, (11:ℤ) ∣ coeff n D-coeff n F ∧
      (((coeff n D-coeff n F)/11:ℤ):ZMod 11) =
        -2*coeff n (PowerSeries.map (Int.castRingHom (ZMod 11)) F * H)) ∧
    (coeff 2 D-coeff 2 F,coeff 3 D-coeff 3 F)=(-22,253) ∧
    (∀ m : ℤ,(∀ n,m ∣ coeff n D-coeff n F) ↔ m ∣ 11) ∧
    ∀ k : ℕ,2≤k → k≤12 → k≡2 [MOD 10] → k≠2 → k=12 := by
  refine ⟨digit,Prod.ext low.1 low.2,?_,?_⟩
  · intro m; constructor
    · intro h; have a := h 2; have b := h 3
      change m ∣ coeff 2 D-coeff 2 F at a; change m ∣ coeff 3 D-coeff 3 F at b
      rw [low.1] at a; rw [low.2] at b
      exact dvd_add b (dvd_mul_of_dvd_right a 11)
    · exact fun h n => h.trans (digit n).1
  · intro k a b e c; change k%10=2%10 at e; omega

end MetaMathlibExt
