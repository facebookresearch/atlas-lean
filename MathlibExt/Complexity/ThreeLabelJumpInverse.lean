/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Inverse of the change-epoch histogram of three independent-draw labels.**
At every time draw one of three labels independently from the same positive law $p$.
Keep its label only when it differs from the preceding draw. Among changes, label $i$
then has probability proportional to $p_i(1-p_i)$. A proposed real histogram
$w$ of total mass one occurs exactly when all three entries are less than $1/2$.
It uniquely determines $p$: normalize the three numbers $1/(1-2w_i)$. Thus label
order and waiting times between changes need not be observed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, considers independent samples from a finite
positive law. Identification from frequencies at label changes after suppressing successive
repeats is proved here. -/
theorem three_label_jump_inverse (w : Fin 3 → ℝ) (norm : (∑ i, w i) = 1) :
    let W := fun (p : Fin 3 → ℝ) i => p i*((∑ j,p j)-p i)
    let J := fun p i => W p i/(∑ j,W p j)
    let fit := fun p => (∀ i,0<p i) ∧ (∑ i,p i)=1 ∧ ∀ i,J p i=w i
    let d := fun i => 1-2*w i
    let H := ∑ i,1/d i
    let recov := fun i => (1/d i)/H
    ((∃ p,fit p) ↔ ∀ i,w i<1/2) ∧ ((∀ i,w i<1/2) → fit recov) ∧ ∀ p,fit p → p=recov := by
  classical
  intro W J fit d H recov
  let E := fun (p : Fin 3 → ℝ) => ![p 1*p 2,p 0*p 2,p 0*p 1]
  let S := fun p => ∑ i,E p i
  let T := fun p : Fin 3 → ℝ => p 0*p 1*p 2
  have fact p i : W p i=S p-E p i := by
    fin_cases i <;> simp [W,S,E,Fin.sum_univ_succ] <;> ring
  have triple p (i : Fin 3) : E p i*p i=T p := by fin_cases i <;> simp [E,T] <;> ring
  have both p : (∑ i,W p i)=2*S p := by
    simp_rw [fact,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    change (3:ℝ)*S p-S p=2*S p; ring
  have posE p (hp : ∀ i,0<p i) (i : Fin 3) : 0<E p i := by
    fin_cases i <;> exact mul_pos (hp _) (hp _)
  have posS p (hp : ∀ i,0<p i) : 0<S p := sum_pos (fun i _ => posE p hp i) univ_nonempty
  have key p (hp : ∀ i,0<p i) i : 1-2*J p i=E p i/S p := by
    dsimp only [J]; rw [both,fact]; field_simp [(posS p hp).ne']; ring
  have inv p (ok : fit p) : (∀ i,w i<1/2) ∧ p=recov := by
    obtain ⟨hp,unit,agree⟩ := ok; have a i := key p hp i; simp_rw [agree] at a
    have pt : 0<T p := mul_pos (mul_pos (hp _) (hp _)) (hp _)
    have pd i : 0<d i := by change 0<1-2*w i; rw [a]; exact div_pos (posE p hp i) (posS p hp)
    have coeff i : 1/d i=(S p/T p)*p i := by
      dsimp only [d]; rw [a]; field_simp [(posE p hp i).ne',(posS p hp).ne',pt.ne'];
      linear_combination -(triple p i)
    have sum : H=S p/T p := by dsimp only [H]; simp_rw [coeff,←mul_sum,unit,mul_one]
    refine ⟨fun i => by have z := pd i; dsimp only [d] at z; linarith only [z],?_⟩
    funext i; dsimp only [recov]; rw [coeff,sum,mul_div_cancel_left₀ _ (div_pos (posS p hp) pt).ne']
  have gen (half : ∀ i,w i<1/2) : fit recov := by
    have pd i : 0<d i := by dsimp only [d]; linarith only [half i]
    have ph : 0<H := sum_pos (fun i _ => one_div_pos.mpr (pd _)) univ_nonempty
    have pos i : 0<recov i := div_pos (one_div_pos.mpr (pd _)) ph
    have sum : (∑ i,recov i)=1 := by dsimp only [recov]; rw [←sum_div]; exact div_self ph.ne'
    have unit : (∑ i,d i)=1 := by
      dsimp only [d]
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,←mul_sum,norm]
      norm_num
    have pt : 0<T recov := mul_pos (mul_pos (pos _) (pos _)) (pos _)
    have e i : E recov i=(T recov*H)*d i := by
      have z := triple recov i; change E recov i*((1/d i)/H)=T recov at z
      field_simp [(pd i).ne',ph.ne'] at z; linarith only [z]
    have s : S recov=T recov*H := by dsimp only [S]; simp_rw [e,←mul_sum,unit,mul_one]
    refine ⟨pos,sum,fun i => ?_⟩
    have z := key recov pos i; rw [e,s,mul_div_cancel_left₀ _ (mul_pos pt ph).ne'] at z
    dsimp only [d] at z; linarith only [z]
  exact ⟨⟨fun ⟨p,h⟩ => (inv p h).1,fun h => ⟨_,gen h⟩⟩,gen,fun p ok => (inv p ok).2⟩

end MathlibExt.Probability
