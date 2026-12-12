/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Deleting one observation from a weighted least-squares fit.**
Let a linear space of fitted vectors have positive observation weights. A full fit $f$
satisfies the normal equations, and $g$ represents evaluation at row $k$ in the weighted
inner product on that space. If leverage $h=w_k g_k<1$, removing the row gives the unique
fit $f-w_k(y_k-f_k)g/(1-h)$. Its prediction residual at the omitted row is
$(y_k-f_k)/(1-h)$, and its remaining-data residual sum of squares is the original full
sum minus $w_k(y_k-f_k)^2/(1-h)$. These are deterministic statements about fitted values.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (linear regression with known design).
Proved here: the deletion update, omitted-row residual and minimized training loss.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem regression_deletion_leverage {I : Type*} [Fintype I] [DecidableEq I]
    (S : Submodule ℝ (I → ℝ)) (w y f g : I → ℝ) (k : I) (hw : ∀ i, 0 < w i)
    (hf : f ∈ S) (hg : g ∈ S) (normal : ∀ z ∈ S, (∑ i, w i * (y i - f i) * z i) = 0)
    (eval : ∀ z ∈ S, (∑ i, w i * g i * z i) = z k) (lev : w k * g k < 1) :
    let e := y k-f k
    let b := w k*e/(1-w k*g k)
    let F := f - b • g
    let P := fun z : I → ℝ => ∑ i,w i*(y i-z i)^2
    let D := fun z : I → ℝ => ∑ i ∈ univ.erase k,w i*(y i-z i)^2
    F ∈ S ∧ y k-F k=e/(1-w k*g k) ∧ D F=P f-w k*e^2/(1-w k*g k) ∧
      ∀ z ∈ S, D z-D F=(∑ i ∈ univ.erase k,w i*(z i-F i)^2) ∧ D F ≤ D z ∧ (D z=D F ↔ z=F) := by
  intro e b F P D
  have den := sub_pos.mpr lev
  have FF : F ∈ S := S.sub_mem hf (S.smul_mem b hg)
  have fv i : F i=f i-b*g i := rfl
  have rk : y k-F k=e/(1-w k*g k) := by rw [fv]; dsimp only [e,b]; field_simp [den.ne']; ring
  have bd : b=w k*(y k-F k) := by rw [rk]; dsimp only [b]; ring
  have full (z : I → ℝ) (hz : z ∈ S) : ∑ i,w i*(y i-F i)*z i=b*z k := by
    have pt i : w i*(y i-F i)*z i=w i*(y i-f i)*z i+b*(w i*g i*z i) := by rw [fv]; ring
    simp_rw [pt]; rw [sum_add_distrib,←mul_sum,normal z hz,eval z hz,zero_add]
  have ortho (z : I → ℝ) (hz : z ∈ S) : (∑ i ∈ univ.erase k,w i*(y i-F i)*z i)=0 := by
    have h := sum_erase_add (f:=fun i => w i*(y i-F i)*z i) univ (mem_univ k)
    rw [full z hz,bd] at h; linarith only [h]
  have gap z (hz : z ∈ S) : D z-D F=(∑ i ∈ univ.erase k,w i*(z i-F i)^2) := by
    have a := ortho (z-F) (S.sub_mem hz FF)
    have pt i : w i*(y i-z i)^2-w i*(y i-F i)^2 =
        w i*(z i-F i)^2-2*(w i*(y i-F i)*(z-F) i) := by simp only [Pi.sub_apply]; ring
    dsimp only [D]; rw [←sum_sub_distrib]; simp_rw [pt]; rw [sum_sub_distrib,←mul_sum,a]; ring
  have loss : D F=P f-w k*e^2/(1-w k*g k) := by
    have a := gap f hf; have pt i : w i*(f i-F i)^2 = b^2*(w i*g i*g i) := by rw [fv]; ring
    simp_rw [pt] at a; rw [←mul_sum] at a
    have h := sum_erase_add (f:=fun i => w i*g i*g i) univ (mem_univ k); rw [eval g hg] at h
    have fullf := sum_erase_add (f:=fun i => w i*(y i-f i)^2) univ (mem_univ k)
    change D f+w k*e^2=P f at fullf
    have z : b^2*((∑ i ∈ univ.erase k,w i*g i*g i))+w k*e^2=w k*e^2/(1-w k*g k) := by
      rw [show (∑ i ∈ univ.erase k,w i*g i*g i)=g k-w k*g k*g k by linarith only [h]]
      dsimp only [b]; field_simp [den.ne']; ring
    linarith only [z,fullf,a]
  refine ⟨FF,rk,loss,?_⟩; intro z hz; have eq := gap z hz
  have nn i : 0≤w i*(z i-F i)^2 := mul_nonneg (hw i).le (sq_nonneg _)
  refine ⟨eq,sub_nonneg.mp (eq ▸ sum_nonneg fun i _ => nn i),⟨?_,fun h => h ▸ rfl⟩⟩
  intro cost; rw [cost,sub_self] at eq
  have rest i (hi : i≠k) : z i=F i := by
    have zero := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp eq.symm i
      (mem_erase.mpr ⟨hi,mem_univ _⟩)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left (hw i).ne'))
  have a := eval (z-F) (S.sub_mem hz FF); simp only [Pi.sub_apply] at a
  rw [sum_eq_single k (fun i _ hi => by rw [rest i hi]; ring) (by simp)] at a
  funext i; by_cases hi : i=k
  · subst i
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp (by linarith only [a] : (1-w k*g k)*(z k-F k)=0)).resolve_left
      den.ne')
  · exact rest i hi

end InformationTheory
