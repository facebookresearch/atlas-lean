/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Mixed biquadratic prime decomposition at three

## References

* J. S. Milne, *Class Field Theory*, I, 1.12.
-/

open Ideal IntermediateField Polynomial Module NumberField
open scoped NumberField IntermediateField
namespace NumberField

private abbrev p : Ideal ℤ := Ideal.span {3}
private instance mbtInst1 : p.IsMaximal :=
  (Ideal.span_singleton_prime (by decide : (3:ℤ)≠0)).mpr
    (by norm_num : Prime (3:ℤ)) |>.isMaximal (by simp)

private lemma rootInt {K : Type*} [Field K] [CharZero K] {x : K} (m : ℤ) (h : x ^ 2 = m) :
    IsIntegral ℤ x := ⟨X^2-C (m:ℤ),monic_X_pow_sub_C _ (by decide : 2≠0),by
    change eval₂ (algebraMap ℤ K) x (X^2-C m)=0
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,h]; simp⟩

private lemma low {K : Type*} [Field K] [CharZero K] {x : K} (m : ℤ) (h : x ^ 2 = m) :
    finrank ℚ ℚ⟮x⟯ ≤ 2 := by
  let P : ℚ[X] := X^2-C (m:ℚ)
  have M : P.Monic := monic_X_pow_sub_C (m:ℚ) (by decide : 2≠0)
  have r : aeval x P=0 := by simp [P,h]
  rw [adjoin.finrank ⟨P,M,r⟩]; exact (natDegree_le_of_dvd (minpoly.dvd ℚ x r) M.ne_zero).trans (by
    change (X^2-C (m:ℚ)).natDegree≤2; compute_degree!)

private lemma ram {K : Type*} [Field K] [NumberField K] (Q : p.primesOver (𝓞 K))
    {a : K} (ha : a ^ 2 = 3 ∨ a ^ 2 = 15) : 2 ≤ Q.val.ramificationIdx ℤ := by
  let q := Q.val; have hq : q.IsPrime := Q.2.1; let := hq; let := Q.2.2
  have neq : p.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by simp [p,Ideal.map_span]
  have mem : (3:𝓞 K) ∈ q := by
    rw [←map_ofNat (algebraMap ℤ (𝓞 K)) 3]; rw [←Ideal.mem_comap]; change (3:ℤ)∈q.under ℤ
    rw [←q.over_def p]; exact Ideal.subset_span (by simp)
  have sq : (3:𝓞 K)∈q^2 := by
    rcases ha with ha|ha
    · let x : 𝓞 K := ⟨a,rootInt 3 (by simpa using ha)⟩
      have e : x ^ 2 = 3 := Subtype.ext ha
      have hx : x∈q := hq.mem_of_pow_mem 2 (e ▸ mem)
      simpa [e] using Ideal.pow_mem_pow hx 2
    · let x : 𝓞 K := ⟨a,rootInt 15 (by simpa using ha)⟩
      have e : x ^ 2 = 15 := Subtype.ext ha
      have hx : x∈q := hq.mem_of_pow_mem 2 (by
        rw [e,show (15:𝓞 K)=5*3 by norm_num]; exact q.mul_mem_left _ mem)
      have h9 : (3:𝓞 K)^2∈q^2 := Ideal.pow_mem_pow mem 2
      have h15 := Ideal.pow_mem_pow hx 2; rw [e] at h15
      convert (q^2).sub_mem ((q^2).mul_mem_left 2 h9) h15 using 1; norm_num
  change 2≤q.ramificationIdx ℤ; rw [IsDedekindDomain.ramificationIdx_eq_multiplicity p q neq]
  have qn : q ≠ ⊥ := by intro h; have := h ▸ mem; simp at this
  apply ((Ideal.prime_of_isPrime qn hq).finiteMultiplicity_iff_ne_zero.mpr neq)
    |>.le_multiplicity_of_pow_dvd
  apply Ideal.dvd_iff_le.mpr
  simpa [p,Ideal.map_span] using (Ideal.span_singleton_le_iff_mem _).mpr sq

private lemma residue {K : Type*} [Field K] [NumberField K] (Q : p.primesOver (𝓞 K))
    {a : K} (ha : a ^ 2 = 5) : 2 ≤ Q.val.inertiaDeg ℤ := by
  let q := Q.val; let := Q.2.1; let := Q.2.2
  let := Ideal.IsMaximal.of_liesOver_isMaximal q p
  let := Ideal.Quotient.field q
  let : Infinite (𝓞 K) := Infinite.of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))
  have d := Ideal.natAbs_pow_inertiaDeg (R := 𝓞 K) 3 q
  by_contra! bad
  have pos := Ideal.inertiaDeg_pos q ℤ
  have one : q.inertiaDeg ℤ=1 := by change q.inertiaDeg ℤ<2 at bad; omega
  have card : Nat.card ((𝓞 K) ⧸ q)=3 := by
    simpa [one,Ideal.absNorm_apply,Submodule.cardQuot_apply] using d.symm
  let := Fintype.ofFinite ((𝓞 K) ⧸ q)
  have z3 : (3 : (𝓞 K) ⧸ q)=0 := by
    rw [←map_ofNat (Ideal.Quotient.mk q) 3,←map_ofNat (algebraMap ℤ (𝓞 K)) 3]
    rw [Ideal.Quotient.eq_zero_iff_mem,←Ideal.mem_comap]
    change (3:ℤ)∈q.under ℤ; rw [←q.over_def p]; exact Ideal.subset_span (by simp)
  let b : 𝓞 K := ⟨a,rootInt 5 (by simpa using ha)⟩; let x := Ideal.Quotient.mk q b
  have e : x ^ 2 = 5 := by
    change (Ideal.Quotient.mk q b)^2=_; rw [←map_pow,show b^2=5 from Subtype.ext ha,map_ofNat]
  have frob := FiniteField.pow_card x; rw [←Nat.card_eq_fintype_card,card] at frob
  have zero : x=0 := by linear_combination (norm := ring_nf) frob-x*e-x*z3
  rw [zero] at e; have : (1:(𝓞 K) ⧸ q)=0 := by linear_combination e+2*z3
  exact one_ne_zero this

private lemma shape {K : Type*} [Field K] [NumberField K] {e f : ℕ} (he : 0 < e) (hf : 0 < f)
    (dim : finrank ℚ K ≤ e * f)
    (lb : ∀ q : p.primesOver (𝓞 K), e≤q.val.ramificationIdx ℤ ∧ f≤q.val.inertiaDeg ℤ) :
    ∃ q : p.primesOver (𝓞 K), q.val.ramificationIdx ℤ=e ∧ q.val.inertiaDeg ℤ=f ∧ ∀ y, y=q := by
  classical
  let := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) p).fintype
  have sum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)
  rw [NumberField.RingOfIntegers.rank] at sum
  let q := Classical.arbitrary (p.primesOver (𝓞 K))
  have card : Fintype.card (p.primesOver (𝓞 K))*(e*f) ≤ finrank ℚ K := by
    simpa [←sum] using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => Nat.mul_le_mul (lb i).1 (lb i).2))
  have c : Fintype.card (p.primesOver (𝓞 K))≤1 := by nlinarith [Nat.mul_pos he hf]
  have sub := Fintype.card_le_one_iff_subsingleton.mp c
  have eq := (Finset.single_le_sum (f := fun q : p.primesOver (𝓞 K) =>
    q.val.ramificationIdx ℤ*q.val.inertiaDeg ℤ) (fun i _ => Nat.zero_le _) (Finset.mem_univ q)
    ).trans (sum ▸ dim)
  obtain ⟨lo,hi⟩ := lb q
  exact ⟨q,by nlinarith,by nlinarith,fun y => Subsingleton.elim y q⟩

set_option maxHeartbeats 750000 in
-- Elaborating the four rings of integers involves several intermediate-field scalar towers.
/-- **Compositum of $\mathbb Q(\sqrt3)$ and $\mathbb Q(\sqrt{15})$: residue degree two at three.**
Let $E$ be a number field containing $x$ with $x^2=3$ and $y$ with $y^2=5$, and put
$A=\mathbb Q(x)$, $B=\mathbb Q(xy)$, $C=\mathbb Q(y)$ and $L=A\sqcup B$. Then $L=A\sqcup C$.
In each of $A$ and $B$ exactly one prime lies above $3$, with ramification index $2$ and
residue degree $1$. In $C$ exactly one prime lies above $3$, with ramification index $1$ and
residue degree $2$ (the prime $3$ is inert in $C$). In $L$ exactly one prime lies above $3$,
with ramification index $2$ and residue degree $2$.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, Chapter I, 1.12, p. 24. The choice $p=3,q=5$, exact prime invariants and uniqueness
are derived here from the worked counterexample. -/
public theorem ramified_quadratic_pair_mixed_biquadratic_at_three
    {E : Type*} [Field E] [NumberField E]
    (x y : E) (hx : x ^ 2 = 3) (hy : y ^ 2 = 5) :
    let A := ℚ⟮x⟯; let B := ℚ⟮x*y⟯; let C := ℚ⟮y⟯; let L := A ⊔ B
    let P := Ideal.span ({3} : Set ℤ)
    L=A ⊔ C ∧
      (∃ Q : P.primesOver (𝓞 A), Q.val.ramificationIdx ℤ=2 ∧ Q.val.inertiaDeg ℤ=1 ∧ ∀ Q', Q'=Q) ∧
      (∃ Q : P.primesOver (𝓞 B), Q.val.ramificationIdx ℤ=2 ∧ Q.val.inertiaDeg ℤ=1 ∧ ∀ Q', Q'=Q) ∧
      (∃ Q : P.primesOver (𝓞 C), Q.val.ramificationIdx ℤ=1 ∧ Q.val.inertiaDeg ℤ=2 ∧ ∀ Q', Q'=Q) ∧
      (∃ Q : P.primesOver (𝓞 L), Q.val.ramificationIdx ℤ=2 ∧ Q.val.inertiaDeg ℤ=2 ∧
        ∀ Q', Q'=Q) := by
  intro A B C L P
  have xn : x≠0 := by intro h; rw [h] at hx; norm_num at hx
  have xA : x∈A := mem_adjoin_simple_self ℚ x; have yC : y∈C := mem_adjoin_simple_self ℚ _
  have xyB : x*y∈B := mem_adjoin_simple_self ℚ _
  have xL := (le_sup_left : A≤L) xA; have xyL := (le_sup_right : B≤L) xyB
  have yL : y∈L := by simpa [xn] using L.div_mem xyL xL
  have eq : L=A⊔C := le_antisymm (sup_le le_sup_left (adjoin_simple_le_iff.mpr
    ((A⊔C).mul_mem ((le_sup_left : A≤A⊔C) xA) ((le_sup_right : C≤A⊔C) yC))))
    (sup_le le_sup_left (adjoin_simple_le_iff.mpr yL))
  have h15 : (x*y)^2=15 := by rw [mul_pow,hx,hy]; norm_num
  have da : finrank ℚ A ≤ 2 := low (x := x) 3 (by simpa using hx)
  have db : finrank ℚ B ≤ 2 := low (x := x*y) 15 (by simpa using h15)
  have dc : finrank ℚ C ≤ 2 := low (x := y) 5 (by simpa using hy)
  have dl : finrank ℚ L ≤ 4 := (finrank_sup_le A B).trans (Nat.mul_le_mul da db)
  have ap : (⟨x,xA⟩ : A)^2=3 := Subtype.ext hx
  have bp : (⟨x*y,xyB⟩ : B)^2=15 := Subtype.ext h15
  have cp : (⟨y,yC⟩ : C)^2=5 := Subtype.ext hy
  have lp : (⟨x,xL⟩ : L)^2=3 := Subtype.ext hx
  have lq : (⟨y,yL⟩ : L)^2=5 := Subtype.ext hy
  refine ⟨eq,shape (K := A) (e := 2) (f := 1) (by decide) (by decide) da ?_,
    shape (K := B) (e := 2) (f := 1) (by decide) (by decide) db ?_,
    shape (K := C) (e := 1) (f := 2) (by decide) (by decide) dc ?_,
    shape (K := L) (e := 2) (f := 2) (by decide) (by decide) dl ?_⟩
  · intro Q; let := Q.2.1; exact ⟨ram (K := A) Q (Or.inl ap),Ideal.inertiaDeg_pos _ _⟩
  · intro Q; let := Q.2.1; exact ⟨ram (K := B) Q (Or.inr bp),Ideal.inertiaDeg_pos _ _⟩
  · intro Q; let := Q.2.1; let := Q.2.2
    exact ⟨Ideal.ramificationIdx_pos _ _,residue (K := C) Q cp⟩
  · intro Q; exact ⟨ram (K := L) Q (Or.inl lp),residue (K := L) Q lq⟩

end NumberField
