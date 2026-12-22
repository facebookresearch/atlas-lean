/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

private lemma duty_kl {I : Type*} [Fintype I] (x y : I → ℝ) (xp : ∀ i, 0 < x i)
    (yp : ∀ i, 0 < y i) (mass : ∑ i, x i = ∑ i, y i) :
    0 ≤ ∑ i,x i*log (x i/y i) ∧ ((∑ i,x i*log (x i/y i))=0 ↔ x=y) := by
  let g := fun i => x i*log (x i/y i)-x i+y i
  have form i : g i = x i*(y i/x i-1-log (y i/x i)) := by
    dsimp only [g]; rw [log_div (xp i).ne' (yp i).ne',log_div (yp i).ne' (xp i).ne']
    field_simp [(xp i).ne']; ring
  have nn i : 0 ≤ g i := by
    rw [form]; exact mul_nonneg (xp i).le (sub_nonneg.mpr
      (log_le_sub_one_of_pos (div_pos (yp i) (xp i))))
  have total : ∑ i,g i = ∑ i,x i*log (x i/y i) := by
    dsimp only [g]; rw [sum_add_distrib,sum_sub_distrib,mass]; ring
  rw [←total]; refine ⟨sum_nonneg fun i _ => nn i,⟨?_,?_⟩⟩
  · intro h; funext i; by_contra ne
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp h i (mem_univ _)
    have diff : y i/x i≠1 := fun eq => ne ((div_eq_one_iff_eq (xp i).ne').mp eq).symm
    rw [form] at z
    exact (mul_pos (xp i) (sub_pos.mpr (log_lt_sub_one_of_pos (div_pos (yp i) (xp i)) diff))).ne' z
  · rintro rfl; simp [g,fun i => (xp i).ne']

/-- **Finite-duty loss in information per active input.**
A binary input selects between distinct strictly positive output laws $p$ and $q$ on a
finite alphabet. The $p$ input is free and the $q$ input costs one unit. At active fraction
$t>0$, information per unit cost falls short of $D(q\Vert p)$ by exactly $D(m_t\Vert p)/t$,
where $m_t=(1-t)p+tq$. The deficit is positive and at most $t\chi^2(q\Vert p)$. The yield
is strictly decreasing in duty, and its unattained supremum is $D(q\Vert p)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §21.2, Theorem 21.4, pp. 414–415 (zero-cost-symbol capacity formula). The
deficit identity is Theorem 4.1, (4.2), p. 67 (golden formula), with the two-point input law
$(1-t,t)$ and reference law $p$. The bound on the deficit is the proof of Proposition 2.21, p. 38,
applied to the mixture $m_t$ against $p$. Proved here: the strict yield comparison.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem finite_duty_information_yield {I : Type*} [Fintype I] (p q : I → ℝ)
    (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i) (pm : ∑ i, p i = 1) (qm : ∑ i, q i = 1)
    (diff : p ≠ q) :
    let D := fun x y : I → ℝ => ∑ i,x i*log (x i/y i)
    let m := fun (t : ℝ) i => (1-t)*p i+t*q i
    let Y := fun t : ℝ => ((1-t)*D p (m t)+t*D q (m t))/t
    let C := ∑ i,(q i-p i)^2/p i
    (∀ t ∈ Set.Ioc (0:ℝ) 1, D q p-Y t=D (m t) p/t ∧ 0<D q p-Y t ∧ D q p-Y t≤t*C) ∧
      StrictAntiOn Y (Set.Ioc (0:ℝ) 1) ∧ IsLUB (Y '' Set.Ioc (0:ℝ) 1) (D q p) := by
  intro D m Y C
  have pos t (h : t ∈ Set.Ioc (0:ℝ) 1) i : 0<m t i :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.2) (pp i).le) (mul_pos h.1 (qp i))
  have norm t : ∑ i,m t i=1 := by dsimp only [m]; rw [sum_add_distrib,←mul_sum,←mul_sum,pm,qm]; ring
  have split t (h : t ∈ Set.Ioc (0:ℝ) 1) (y : I → ℝ) (hy : ∀ i,0<y i) :
      (1-t)*D p y+t*D q y = (1-t)*D p (m t)+t*D q (m t)+D (m t) y := by
    dsimp only [D]; simp_rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _
    rw [log_div (pp i).ne' (hy i).ne',log_div (qp i).ne' (hy i).ne',
      log_div (pp i).ne' (pos t h i).ne',
      log_div (qp i).ne' (pos t h i).ne',log_div (pos t h i).ne' (hy i).ne']; dsimp only [m]; ring
  have self : D p p=0 := by simp [D,fun i => (pp i).ne']
  have nz t (ht : t ∈ Set.Ioc (0:ℝ) 1) : m t≠p := by
    intro eq; apply diff; funext i; have e := congrFun eq i; dsimp only [m] at e
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp (by linarith only [e] : t*(p i-q i)=0)).resolve_left ht.1.ne')
  have cert t (ht : t ∈ Set.Ioc (0:ℝ) 1) : D q p-Y t=D (m t) p/t ∧ 0<D q p-Y t ∧ D q p-Y t≤t*C := by
    have id := split t ht p pp; rw [self,mul_zero,zero_add] at id
    have eq : D q p-Y t=D (m t) p/t := by dsimp only [Y]; field_simp [ht.1.ne']; linarith only [id]
    have k := duty_kl (m t) p (pos t ht) pp ((norm t).trans pm.symm)
    have upper i : m t i*log (m t i/p i) ≤ t^2*((q i-p i)^2/p i)+(m t i-p i) := by
      have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (pos t ht i) (pp i)))
        (pos t ht i).le
      apply h.trans; apply le_of_eq; dsimp only [m]; field_simp [(pp i).ne']; ring
    have bound := sum_le_sum (s:=univ) fun i _ => upper i
    rw [sum_add_distrib,←mul_sum,sum_sub_distrib,norm,pm,sub_self,add_zero] at bound
    refine ⟨eq,?_,?_⟩ <;> rw [eq]
    · exact div_pos (lt_of_le_of_ne k.1 (fun e => nz t ht (k.2.mp e.symm))) ht.1
    · apply (div_le_iff₀ ht.1).mpr; linarith only [bound]
  refine ⟨cert,?_,?_⟩
  · intro s hs t ht st
    have kp := duty_kl p (m s) pp (pos s hs) (pm.trans (norm s).symm)
    have kt := duty_kl (m t) (m s) (pos t ht) (pos s hs) ((norm t).trans (norm s).symm)
    have ps : 0<D p (m s) := lt_of_le_of_ne kp.1 (fun e => nz s hs (kp.2.mp e.symm).symm)
    have e := split t ht (m s) (pos s hs)
    dsimp only [Y]; apply (div_lt_div_iff₀ ht.1 hs.1).mpr
    have a := mul_pos (sub_pos.mpr st) ps; have b := mul_nonneg hs.1.le kt.1
    change 0 ≤ s*D (m t) (m s) at b; nlinarith only [a,b,congrArg (fun v : ℝ => s*v) e]
  · refine ⟨?_,?_⟩
    · rintro _ ⟨t,ht,rfl⟩; linarith only [(cert t ht).2.1]
    · intro z upper; by_contra! bad
      have non : 0 ≤ C := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (pp i).le
      let t := min 1 ((D q p-z)/(C+1))
      have ht : t ∈ Set.Ioc (0:ℝ) 1 :=
        ⟨lt_min zero_lt_one (div_pos (sub_pos.mpr bad) (by linarith)),min_le_left _ _⟩
      have small := (le_div_iff₀ (by linarith : 0<C+1)).mp (min_le_right 1 ((D q p-z)/(C+1)))
      change t*(C+1) ≤ _ at small; have cap := upper (Set.mem_image_of_mem Y ht)
      linarith only [small,cap,(cert t ht).2.2,ht.1]

end InformationTheory
