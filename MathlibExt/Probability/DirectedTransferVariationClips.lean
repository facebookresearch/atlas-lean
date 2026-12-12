/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Fixed-size reference transfers as variation probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, finite event distance and half-norm, p. 169. Vadhan identifies statistical difference with
a half-norm. The directed-transfer readout and its saturation fibers are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DirectedTransferVariationClips
open Finset

/-- **Change of variation after shifting a fixed mass in the reference.** The signed
residuals on the two affected labels are $u,v$. Subtract $h$ from the first residual and
add it to the second; all other coordinates cancel from the loss change. A probability
experiment must supply reference masses allowing the chosen transfers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, finite event distance and half-norm, p. 169. Vadhan gives the half-norm formula for
variation. This directed two-label transfer is defined here. -/
noncomputable def changeTV (h u v : ℝ) := (|u-h|-|u|+|v+h|-|v|)/2

private theorem scalarParts (h t : ℝ) (ph : 0 < h) :
    let a := min h (max t 0); let b := min h (max (-t) 0)
    a=max (a-b) 0 ∧ b=max (-(a-b)) 0 := by
  intro a b
  have na : 0 ≤ a := le_min ph.le (le_max_right ..)
  have nb : 0 ≤ b := le_min ph.le (le_max_right ..)
  rcases le_total 0 t with ht|ht
  · have z : b=0 := by simp [b,max_eq_right (neg_nonpos.mpr ht),ph.le]
    simp [z,max_eq_left na,max_eq_right (neg_nonpos.mpr na)]
  · have z : a=0 := by simp [a,max_eq_right ht,ph.le]
    simp [z,max_eq_right (neg_nonpos.mpr nb),max_eq_left nb]

private theorem scalarLoss (a b h : ℝ) (ph : 0 < h) :
    changeTV h a b=h-min h (max a 0)-min h (max (-b) 0) := by
  dsimp [changeTV]; simp only [abs_eq_max_neg,max_def,min_def]; split_ifs <;> linarith

/-- **All directed transfers recover each signed discrepancy clipped to the budget.**
Use a strictly positive budget and a finite alphabet with at least three labels. Candidate
signed discrepancy vectors have total zero. The two directions give sums of absolute clips
and differences of signed clips. Together these determine the signed clips uniquely, and
anything beyond saturation is invisible. The example gives distinct balanced vectors with
identical readings, not just opposite choices of sign.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, finite event distance and half-norm, p. 169. Vadhan measures finite variation by absolute
discrepancies. The signed clipping inverse from fixed transfers is proved here. -/
theorem identify {I : Type*} [Fintype I] (many : 3 ≤ Fintype.card I) (x y : I → ℝ)
    (hx : (∑ i, x i) = 0) (hy : (∑ i, y i) = 0) (h : ℝ) (ph : 0 < h) :
    let pos := fun t : ℝ ↦ min h (max t 0); let neg := fun t : ℝ ↦ pos (-t)
    let clip := fun t ↦ pos t-neg t
    (∀ a b,changeTV h a b=h-pos a-neg b) ∧
      ((∀ i j,i≠j → changeTV h (x i) (x j)=changeTV h (y i) (y j)) ↔
        ∀ i,clip (x i)=clip (y i)) ∧
      (∀ i j : Fin 3,changeTV h (![2*h,-2*h,0] i) (![2*h,-2*h,0] j)=
        changeTV h (![3*h,-3*h,0] i) (![3*h,-3*h,0] j)) := by
  classical
  intro pos neg clip
  have parts t : pos t=max (clip t) 0 ∧ neg t=max (-(clip t)) 0 := scalarParts h t ph
  have scalar a b : changeTV h a b=h-pos a-neg b := scalarLoss a b h ph
  refine ⟨scalar,⟨?_,?_⟩,?_⟩
  · intro data; have cross i j (ne : i≠j) : pos (x i)-pos (y i)=neg (y j)-neg (x j) := by
      have d := data i j ne; rw [scalar,scalar] at d; linarith
    have third (i j : I) : ∃ k,k≠i ∧ k≠j := by
      have card := card_le_two (a := i) (b := j)
      have lt : ({i,j} : Finset I).card < (univ : Finset I).card := by rw [card_univ]; omega
      obtain ⟨k,_,out⟩ := exists_mem_notMem_of_card_lt_card lt
      exact ⟨k,by simpa [not_or] using out⟩
    let o : I := Classical.choice (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I))
    let d := pos (x o)-pos (y o)
    have const i : pos (x i)-pos (y i)=d := by
      obtain ⟨k,ki,ko⟩ := third i o; exact (cross i k ki.symm).trans (cross o k ko.symm).symm
    have both i : neg (y i)-neg (x i)=d := by
      obtain ⟨j,ji,_⟩ := third i i; exact (cross j i ji).symm.trans (const j)
    have van (v : I → ℝ) (zero : (∑ i,v i)=0) : ∃ i,pos (v i)=0 := by
      by_contra! none; have strict i : 0 < v i := by
        by_contra! bad; exact none i (by simp [pos,max_eq_right bad,ph.le])
      let _ : Nonempty I := ⟨o⟩; exact (sum_pos (fun i _ ↦ strict i) univ_nonempty).ne' zero
    obtain ⟨i,zi⟩ := van x hx; obtain ⟨j,zj⟩ := van y hy
    have nn t : 0 ≤ pos t := le_min ph.le (le_max_right ..)
    have z : d=0 := by linarith only [const i,const j,zi,zj,nn (y i),nn (x j)]
    intro k; dsimp [clip]; linarith only [const k,both k,z]
  · intro eq i j _
    rw [scalar,scalar,(parts (x i)).1,(parts (x j)).2,eq i,eq j,← (parts _).1,← (parts _).2]
  · have sat (t : ℝ) (ht : h ≤ t) : pos t=h ∧ pos (-t)=0 := by
      have l := ph.le.trans ht
      simp [pos,max_eq_left l,min_eq_left ht,max_eq_right (neg_nonpos.mpr l),ph.le]
    obtain ⟨p2,n2⟩ := sat (2*h) (by linarith)
    obtain ⟨p3,n3⟩ := sat (3*h) (by linarith)
    have p (i : Fin 3) : pos (![2*h,-2*h,0] i)=pos (![3*h,-3*h,0] i) := by
      fin_cases i <;> simp [p2,p3,n2,n3,neg_mul]
    have n (i : Fin 3) : neg (![2*h,-2*h,0] i)=neg (![3*h,-3*h,0] i) := by
      fin_cases i <;> simp [neg,p2,p3,n2,n3,neg_mul]
    intro i j; rw [scalar,scalar,p,n]

end MathlibExt.Probability.DirectedTransferVariationClips
