/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic

/-!
# Double cosets of positive-determinant integral matrices of size two

## References

* J. S. Milne, *Modular Functions and Modular Forms*, v1.31, Example 5.32.
-/

namespace Matrix
open scoped MatrixGroups
private abbrev M := Matrix (Fin 2) (Fin 2) ℤ
private abbrev G := SL(2,ℤ)
private def rel (A B : M) := ∃ U V : G, B=(U:M)*A*(V:M)
private def dmat (a d : ℤ) : M := !![a,0;0,d]
private def elem (a b c d : ℤ) (h : a * d - b * c = 1) : G :=
  ⟨!![a,b;c,d],by simpa [det_fin_two_of] using h⟩
private def content (B : M) : ℕ := Finset.univ.gcd fun v : Fin 2 × Fin 2 => (B v.1 v.2).natAbs

private lemma rr (A : M) : rel A A := ⟨1,1,by simp⟩
private lemma rt {A B C : M} (h : rel A B) (k : rel B C) : rel A C := by
  obtain ⟨u,v,hu⟩ := h; obtain ⟨w,z,hz⟩ := k
  exact ⟨w*u,v*z,by rw [hz,hu]; simp only [SpecialLinearGroup.coe_mul,mul_assoc]⟩
private lemma rs {A B : M} (h : rel A B) : rel B A := by
  obtain ⟨u,v,rfl⟩ := h; refine ⟨u⁻¹,v⁻¹,?_⟩
  have h₁ : (↑(u⁻¹) : M)*(u:M)=1 := congrArg Subtype.val (inv_mul_cancel u)
  have h₂ : (v:M)*(↑(v⁻¹):M)=1 := congrArg Subtype.val (mul_inv_cancel v)
  simp only [←mul_assoc,h₁,one_mul]; rw [mul_assoc,h₂,mul_one]
private lemma left (u : G) (A : M) : rel A ((u:M)*A) := ⟨u,1,by simp⟩
private lemma right (A : M) (v : G) : rel A (A*(v:M)) := ⟨1,v,by simp⟩
private lemma detRel {A B : M} (h : rel A B) : B.det=A.det := by
  obtain ⟨u,v,rfl⟩ := h; simp [det_mul]

private lemma dvdContent (k : ℕ) (A : M) : k ∣ content A ↔ ∀ i j, (k:ℤ) ∣ A i j := by
  simp only [content,Finset.dvd_gcd_iff,Finset.mem_univ,true_implies,←Int.natCast_dvd,Prod.forall]
private lemma preserves {A B : M} (h : rel A B) : content A ∣ content B := by
  obtain ⟨U,V,rfl⟩ := h; apply (dvdContent ..).mpr
  have D := (dvdContent (content A) A).mp (dvd_refl _)
  intro i j; rw [Matrix.mul_apply]; apply Finset.dvd_sum; intro k _; apply dvd_mul_of_dvd_left
  rw [Matrix.mul_apply]; exact Finset.dvd_sum fun m _ => dvd_mul_of_dvd_right (D m k) _
private lemma invariant {A B : M} (h : rel A B) : content A=content B :=
  Nat.dvd_antisymm (preserves h) (preserves (rs h))
private lemma cDiag (a d : ℕ) (h : a ∣ d) : content (dmat a d)=a := by
  apply Nat.dvd_antisymm
  · have h₁ := (dvdContent _ _).mp (dvd_refl (content (dmat a d))) 0 0
    exact Int.natCast_dvd_natCast.mp h₁
  · apply (dvdContent ..).mpr; intro i j
    fin_cases i <;> fin_cases j <;> simp [dmat,Int.natCast_dvd_natCast.mpr h]

private lemma pivotB {A B : M} (h : rel A B) (q : ℤ) :
    ∃ C : M, rel A C ∧ C 0 0=B 0 1-q*B 0 0 := by
  let V := elem (-q) (-1) 1 0 (by ring)
  exact ⟨B*(V:M),rt h (right B V),by simp [V,elem,Matrix.mul_apply,Fin.sum_univ_two]; ring⟩
private lemma pivotC {A B : M} (h : rel A B) (q : ℤ) :
    ∃ C : M, rel A C ∧ C 0 0=B 1 0-q*B 0 0 := by
  let U := elem (-q) 1 (-1) 0 (by ring)
  exact ⟨(U:M)*B,rt h (left U B),by simp [U,elem,Matrix.mul_apply,Fin.sum_univ_two]; ring⟩

private lemma normal (A : M) (hn : 0 < A.det) : ∃ a d : ℕ, 0<a ∧ 0<d ∧ a∣d ∧ rel A (dmat a d) := by
  classical
  let P := fun n : ℕ => 0<n ∧ ∃ B, rel A B ∧ B 0 0 = (n:ℤ)
  have candidate (B : M) (h : rel A B) (nz : B 0 0 ≠ 0) : P (B 0 0).natAbs := by
    refine ⟨Int.natAbs_pos.mpr nz,?_⟩
    by_cases sign : 0≤B 0 0
    · exact ⟨B,h,(Int.natAbs_of_nonneg sign).symm⟩
    · let S := elem (-1) 0 0 (-1) (by decide)
      exact ⟨(S:M)*B,rt h (left S B),by simp [S,elem,Matrix.mul_apply,Fin.sum_univ_two,
        abs_of_neg (lt_of_not_ge sign)]⟩
  have ex : ∃ n,P n := by
    by_cases h : A 0 0=0
    · have nz : A 1 0≠0 := by intro z; simp [det_fin_two,h,z] at hn
      obtain ⟨B,eqv,e⟩ := pivotC (rr A) 0
      exact ⟨_,candidate B eqv (by simpa [e] using nz)⟩
    · exact ⟨_,candidate A (rr A) h⟩
  let a := Nat.find ex
  obtain ⟨pos,B,ab,ha⟩ := Nat.find_spec ex
  change B 0 0=(a:ℤ) at ha; change 0<a at pos
  have za : (0:ℤ)<a := by exact_mod_cast pos
  have divides (b : ℤ) (op : ∀ q : ℤ, ∃ C : M, rel A C ∧ C 0 0=b-q*a) : (a:ℤ) ∣ b := by
    apply Int.dvd_of_emod_eq_zero; by_contra nz
    obtain ⟨C,e,h⟩ := op (b/a)
    have modEq : C 0 0=b%a := by rw [h]; have := Int.mul_ediv_add_emod b a; linarith
    have small := Int.emod_lt_of_pos b za; have nonneg := Int.emod_nonneg b za.ne'
    have lb := Nat.find_min' ex (candidate C e (modEq ▸ nz)); change a≤(C 0 0).natAbs at lb
    rw [modEq] at lb; have e' := Int.natAbs_of_nonneg nonneg; omega
  have db : (a:ℤ) ∣ B 0 1 := divides _ (fun q => by simpa only [ha] using pivotB ab q)
  have dc : (a:ℤ) ∣ B 1 0 := divides _ (fun q => by simpa only [ha] using pivotC ab q)
  obtain ⟨b,hb⟩ := db; obtain ⟨c,hc⟩ := dc
  let d := B 1 1-(a:ℤ)*c*b
  let U := elem 1 0 (-c) 1 (by ring); let V := elem 1 (-b) 0 1 (by ring)
  have mat : dmat a d = (U:M)*B*(V:M) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dmat,U,V,elem,Matrix.mul_apply,Matrix.vecMul,dotProduct,
        Fin.sum_univ_two,ha,hb,hc,d] <;> ring
  have hD := rt ab (show rel B (dmat a d) from ⟨U,V,mat⟩)
  have det := detRel hD; rw [dmat,det_fin_two_of] at det; simp only [zero_mul,sub_zero] at det
  have dp : 0<d := pos_of_mul_pos_right (det ▸ hn) za.le
  let T := elem 1 1 0 1 (by ring)
  have hT := rt hD (left T (dmat a d))
  have chain : (a:ℤ)∣d := divides d (fun q => by
    obtain ⟨C,eqv,e⟩ := pivotB hT q
    exact ⟨C,eqv,by simpa [T,elem,dmat,Matrix.mul_apply,Fin.sum_univ_two] using e⟩)
  obtain ⟨d',eqd⟩ := Int.eq_ofNat_of_zero_le dp.le
  exact ⟨a,d',pos,by omega,Int.natCast_dvd_natCast.mp (eqd ▸ chain),eqd ▸ hD⟩

/-- **The full-level Hecke double cosets at a fixed positive determinant.**
Two integral matrices of size two and the same positive determinant are in the same
$\mathrm{SL}_2(\mathbb Z)$ double coset exactly when their entries have the same positive
content (the gcd of their absolute values). For such a matrix $A$, there is exactly one pair
of positive natural numbers $(a,d)$ such that $a\mid d$, $a$ is the content of $A$, $ad=\det A$,
and $A$ lies in the double coset of the diagonal matrix $\mathrm{diag}(a,d)$.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), version 1.31, §5, Example 5.32, p. 82, gives the positive diagonal representatives. The content criterion is derived here. -/
public theorem positive_determinant_hecke_double_coset_invariants (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hn : 0 < A.det) :
    let c := fun B : Matrix (Fin 2) (Fin 2) ℤ => Finset.univ.gcd fun v : Fin 2 × Fin 2 =>
      (B v.1 v.2).natAbs
    let same := fun B D : Matrix (Fin 2) (Fin 2) ℤ => ∃ U V : SL(2,ℤ), D=U.val*B*V.val
    let rep := fun a d : ℕ => (!![(a:ℤ),0;0,(d:ℤ)] : Matrix (Fin 2) (Fin 2) ℤ)
    (∃! h : ℕ × ℕ, 0<h.1 ∧ 0<h.2 ∧ h.1 ∣ h.2 ∧ h.1=c A ∧
      (h.1:ℤ)*h.2=A.det ∧ same A (rep h.1 h.2)) ∧
      ∀ B, B.det=A.det → (same A B ↔ c A=c B) := by
  intro c same rep
  obtain ⟨a,d,ha,hd,hdv,e⟩ := normal A hn
  have ca : content A=a := (invariant e).trans (cDiag a d hdv)
  have ad : (a:ℤ)*d=A.det := by simpa [dmat,det_fin_two_of] using detRel e
  constructor
  · refine ⟨(a,d),⟨ha,hd,hdv,ca.symm,ad,e⟩,?_⟩
    rintro ⟨b,f⟩ ⟨_,_,_,hb,hbf,_⟩; change b=content A at hb; rw [ca] at hb; subst b
    exact Prod.ext rfl (by exact_mod_cast (mul_left_cancel₀ (by exact_mod_cast ha.ne' : (a:ℤ)≠0)
      (hbf.trans ad.symm)))
  · intro B detB; refine ⟨invariant,?_⟩; intro cont
    obtain ⟨b,f,hb,hf,dv,k⟩ := normal B (by omega)
    have h : a=b := ca.symm.trans (cont.trans ((invariant k).trans (cDiag b f dv)))
    subst b; have E : (a:ℤ)*f=A.det := by simpa [dmat,det_fin_two_of,detB] using detRel k
    have hfd : f=d := by
      exact_mod_cast (mul_left_cancel₀ (by exact_mod_cast ha.ne' : (a:ℤ)≠0) (E.trans ad.symm))
    subst f; exact rt e (rs k)

end Matrix
