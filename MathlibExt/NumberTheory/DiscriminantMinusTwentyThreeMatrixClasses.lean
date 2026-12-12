/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.UniqueReducedFormInClass
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic

/-!
# Integral conjugacy at discriminant minus twenty-three

Attach to a matrix $M$ the binary form $v\mapsto\det(v,Mv)$. Together with the trace,
this form recovers $M$. Orient the lattice to make the form positive and reduce it:
the three reduced triples of discriminant $-23$ distinguish the three classes.
-/

namespace MathlibExt.NumberTheory
open Matrix BinaryQuadraticForm
open scoped MatrixGroups

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
private def q (M : Mat) := (M 1 0, M 1 1-M 0 0, -M 0 1)
private def act (M : Mat) (P : Matˣ) : Mat := (↑P⁻¹ : Mat)*M*P
private def rel (M N : Mat) := ∃ P : Matˣ, act M P=N
private lemma comp (M : Mat) (P Q : Matˣ) : act (act M P) Q=act M (P*Q) := by
  simp [act,mul_assoc]
private lemma trans {M N K : Mat} : rel M N → rel N K → rel M K := by
  rintro ⟨p,rfl⟩ ⟨q,rfl⟩; exact ⟨_,(comp ..).symm⟩
private lemma symm {M N : Mat} : rel M N → rel N M := by
  rintro ⟨p,rfl⟩; exact ⟨p⁻¹,by rw [comp]; simp [act]⟩
private lemma qact (M : Mat) (g : SL(2, ℤ)) :
    q (act M (SpecialLinearGroup.toGL g))=substitute (q M) g := by
  change q (((g⁻¹ : SL(2, ℤ)):Mat)*M*(g:Mat))=_
  rw [SpecialLinearGroup.coe_inv,adjugate_fin_two]
  simp only [q,substitute,Matrix.mul_apply,Fin.sum_univ_two]; norm_num
  constructor
  · ring
  · constructor <;> ring
private def flip : Matˣ := ⟨!![1,0;0,-1],!![1,0;0,-1],by decide,by decide⟩
private lemma flipQ (M : Mat) : q (act M flip)=(-(q M).1,(q M).2.1,-(q M).2.2) := by
  simp only [act,q,flip,Units.inv_mk,Units.val_mk,Matrix.mul_apply,Fin.sum_univ_two]; norm_num
private lemma determines {M N : Mat} (h : q M = q N) (t : M.trace = N.trace) : M=N := by
  simp only [q,Prod.mk.injEq] at h; rw [trace_fin_two,trace_fin_two] at t
  ext i j; fin_cases i <;> fin_cases j
  · change M 0 0=N 0 0; omega
  · change M 0 1=N 0 1; omega
  · change M 1 0=N 1 0; omega
  · change M 1 1=N 1 1; omega

private def reps : Fin 3 → Mat := ![!![0,-6;1,1],!![0,-3;2,1],!![-6,-12;4,7]]
private def normal : Fin 3 → Mat := ![!![0,-6;1,1],!![0,-3;2,1],!![1,-3;2,0]]
private lemma bridge (i : Fin 3) : rel (reps i) (normal i) := by
  fin_cases i
  · exact ⟨1,by simp [act]; rfl⟩
  · exact ⟨1,by simp [act]; rfl⟩
  · let p : Matˣ := ⟨!![-2,1;1,-1],!![-1,-1;-1,-2],by decide,by decide⟩
    exact ⟨p,by decide⟩
private lemma normred (i : Fin 3) :
    IsGaussReduced (q (normal i)).1 (q (normal i)).2.1 (q (normal i)).2.2 := by
  fin_cases i <;> norm_num [normal,q,IsGaussReduced,discrim]
private lemma table {A B C : ℤ} (r : IsGaussReduced A B C) (d : discrim A B C = -23) :
    ∃ i, (A,B,C)=q (normal i) := by
  have aa := r.pos; have cc := r.le; obtain ⟨bl,br⟩ := r.loose_bounds
  change B^2-4*A*C= -23 at d
  have bound : A≤2 := by
    nlinarith [mul_nonneg (by omega : 0≤A-B) (by omega : 0≤A+B),
      mul_nonneg aa.le (sub_nonneg.mpr cc)]
  have bnd := r.boundary
  have c : C=3 ∨ C=6 := by
    interval_cases A <;> interval_cases B <;> norm_num at d <;> omega
  rcases c with rfl|rfl <;> interval_cases A <;> interval_cases B <;>
    norm_num at d <;> norm_num at bnd <;>
    first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩
private lemma classifyPos {M : Mat} (pos : 0 < (q M).1)
    (disc : discrim (q M).1 (q M).2.1 (q M).2.2 = -23)
    (tr : M.trace = 1) : ∃ i, rel M (normal i) := by
  obtain ⟨⟨a,b,c⟩,⟨⟨g,hg⟩,red⟩,_⟩ := MetaMathlibExt.existsUnique_gaussReduced_properlyEquivalent
    (q M) pos (by omega)
  obtain ⟨i,hi⟩ := table red (hg ▸ (discrim_substitute (q M) g).trans disc)
  refine ⟨i,SpecialLinearGroup.toGL g,determines ((qact M g).trans (hg.symm.trans hi)) ?_⟩
  rw [act,trace_units_conj',tr]; fin_cases i <;> decide
private lemma uniqueNormal {i j : Fin 3} (h : rel (normal i) (normal j)) : i=j := by
  obtain ⟨p,ep⟩ := h
  rcases Int.isUnit_iff.mp (Matrix.isUnits_det_units p) with det|det
  · let g : SL(2, ℤ) := ⟨p.val,det⟩
    have pEq : SpecialLinearGroup.toGL g=p := Units.ext rfl
    have equal := MetaMathlibExt.GaussClassNumberTotient.eq_of_equiv_of_reduced
      (normred i) (normred j)
      ⟨g,by rw [← qact,pEq,ep]⟩
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  · have fd : ((p*flip).val:Mat).det=1 := by rw [Units.val_mul,det_mul,det]; decide
    let g : SL(2, ℤ) := ⟨(p*flip).val,fd⟩
    have pEq : SpecialLinearGroup.toGL g=p*flip := Units.ext rfl
    have e := qact (normal i) g; rw [pEq,← comp,ep,flipQ] at e
    have v := substitute_fst_pos (normred i).pos (normred i).discrim_neg g
    rw [← e] at v; exact False.elim ((not_lt_of_ge (neg_nonpos.mpr (normred j).pos.le)) v)

/-- **Three integral conjugacy classes have quadratic discriminant minus twenty-three.**
The matrices $\begin{pmatrix}0&-6\\1&1\end{pmatrix}$, $\begin{pmatrix}0&-3\\2&1\end{pmatrix}$ and
$\begin{pmatrix}-6&-12\\4&7\end{pmatrix}$ solve $A^2-A+6I=0$. Every integral two-by-two matrix
solving that equation is conjugate under $\mathrm{GL}_2(\mathbb Z)$ to exactly one of them.

Source: Keith Conrad, *Ideal classes and matrix conjugation over ℤ*, Example 3.3, p. 8,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/matrixconj.pdf>. Conrad uses the
Latimer–MacDuffee correspondence. The direct proof by binary form reduction is derived here. -/
public theorem discriminant_minus_twenty_three_matrix_classes :
    let R : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![0,-6;1,1],!![0,-3;2,1],!![-6,-12;4,7]]
    (∀ i, R i ^ 2 - R i + 6 • 1 = 0) ∧ ∀ M, M ^ 2 - M + 6 • 1 = 0 →
      ∃! i, ∃ P : GL (Fin 2) ℤ, (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * M * P = R i := by
  intro R; refine ⟨fun i ↦ by fin_cases i <;> decide,?_⟩; intro M poly
  change ∃! i, rel M (reps i)
  have en (i j : Fin 2) := congrArg (fun X : Mat ↦ X i j) poly
  have e := en 0 0; have f := en 1 0
  change (M^2-M+6 • 1 : Mat) 0 0=0 at e; change (M^2-M+6 • 1 : Mat) 1 0=0 at f
  norm_num [sq,Matrix.mul_apply,Matrix.ofNat_apply,Fin.sum_univ_two] at e f
  have nz : M 1 0≠0 := by intro h; rw [h] at e; nlinarith [sq_nonneg (2*M 0 0-1)]
  have t : M 0 0+M 1 1=1 := by apply mul_left_cancel₀ nz; linear_combination f
  have tr : M.trace=1 := (trace_fin_two M).trans t
  have disc : discrim (q M).1 (q M).2.1 (q M).2.2= -23 := by
    dsimp [discrim,q]; linear_combination (M 1 1-3*M 0 0+1)*t+4*e
  have ex : ∃ i, rel M (normal i) := by
    rcases lt_or_gt_of_ne nz with neg|pos
    · have fl := flipQ M
      have d : discrim (q (act M flip)).1 (q (act M flip)).2.1 (q (act M flip)).2.2= -23 := by
        rw [fl]; dsimp [discrim] at disc ⊢; linear_combination disc
      obtain ⟨i,hi⟩ := classifyPos (M := act M flip) (by rw [fl]; exact neg_pos.mpr neg) d
        ((trace_units_conj' flip M).trans tr)
      exact ⟨i,trans ⟨flip,rfl⟩ hi⟩
    · exact classifyPos pos disc tr
  obtain ⟨i,hi⟩ := ex; exact ⟨i,trans hi (symm (bridge i)),fun j hj ↦
    uniqueNormal (trans (symm (trans hj (bridge j))) hi)⟩

end MathlibExt.NumberTheory
