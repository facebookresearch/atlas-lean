/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Finset

namespace InformationTheory

private def edgeZ (e : Bool) : ℤ := if e then 1 else 0
private def edgeR (e : Bool) : ℝ := if e then 1 else 0

/-- **A third difference prices changes in balanced comparison-dropout histograms.**
Compare two bipartite schedules on the same finite rows and columns, with identical row and
column loads. Each row has $m$ or $m+1$
comparisons and each column has $n$ or $n+1$. Remove one row and one column, counting a common
comparison only once. Sum an arbitrary real charge on the lost count across all dropout pairs.
The change in that sum is the change in the number of occupied high-row/high-column cells times
$f(s-1)-3f(s)+3f(s+1)-f(s+2)$, where $s=m+n$. Thus the first two raw moments of losses cannot
tell such schedules apart. The cubic charge alone, however, agrees exactly when all charge sums
agree, even if the underlying assignments differ.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise I.13, p. 177, for erasing an observation rather than changing its value.
Proved here: the comparison of entire loss histograms under dependent row and column erasures.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem dropout_histogram_third_difference {I J : Type} [Fintype I] [Fintype J]
    (E F : I → J → Bool) (hi : I → Bool) (hj : J → Bool) (m n : ℕ) :
    let v := fun (b : Bool) => if b then (1:ℤ) else 0
    let row := fun (G : I → J → Bool) i => ∑ j,v (G i j)
    let col := fun (G : I → J → Bool) j => ∑ i,v (G i j)
    let H := fun (G : I → J → Bool) => ∑ i,∑ j,if hi i && hj j && G i j then (1:ℝ) else 0
    let total := fun (G : I → J → Bool) (f : ℤ → ℝ) =>
      ∑ i,∑ j,f (row G i+col G j-v (G i j))
    let s : ℤ := m+n
    (∀ i,row E i=m+v (hi i) ∧ row F i=m+v (hi i)) →
    (∀ j,col E j=n+v (hj j) ∧ col F j=n+v (hj j)) →
      (∀ f,total E f-total F f=(H E-H F)*(f (s-1)-3*f s+3*f (s+1)-f (s+2))) ∧
      (∀ a b c : ℝ, total E (fun k => a*(k:ℝ)^2+b*k+c)=total F (fun k => a*(k:ℝ)^2+b*k+c)) ∧
      (total E (fun k => (k:ℝ)^3)=total F (fun k => (k:ℝ)^3) ↔ ∀ f,total E f=total F f) := by
  let s : ℤ := m+n
  let row := fun (G : I → J → Bool) i => ∑ j,edgeZ (G i j)
  let col := fun (G : I → J → Bool) j => ∑ i,edgeZ (G i j)
  let H := fun (G : I → J → Bool) => ∑ i,∑ j,if hi i && hj j && G i j then (1:ℝ) else 0
  let tot := fun (G : I → J → Bool) (f : ℤ → ℝ) => ∑ i,∑ j,f (row G i+col G j-edgeZ (G i j))
  change (∀ i,row E i=m+edgeZ (hi i) ∧ row F i=m+edgeZ (hi i)) →
    (∀ j,col E j=n+edgeZ (hj j) ∧ col F j=n+edgeZ (hj j)) →
    (∀ f,tot E f-tot F f=(H E-H F)*(f (s-1)-3*f s+3*f (s+1)-f (s+2))) ∧
    (∀ a b c : ℝ,tot E (fun k => a*(k:ℝ)^2+b*k+c)=tot F (fun k => a*(k:ℝ)^2+b*k+c)) ∧
    (tot E (fun k => (k:ℝ)^3)=tot F (fun k => (k:ℝ)^3) ↔ ∀ f,tot E f=tot F f)
  intro rows cols
  let d := fun i j => edgeR (E i j)-edgeR (F i j)
  have castE (b : Bool) : (edgeZ b:ℝ)=edgeR b := by cases b <;> norm_num [edgeR,edgeZ]
  have zr (i : I) : ∑ j,d i j=0 := by
    dsimp [d]; rw [sum_sub_distrib,sub_eq_zero]; simp_rw [← castE]; exact_mod_cast
      (show row E i=row F i from (rows i).1.trans (rows i).2.symm)
  have zc (j : J) : ∑ i,d i j=0 := by
    dsimp [d]; rw [sum_sub_distrib,sub_eq_zero]; simp_rw [← castE]; exact_mod_cast
      (show col E j=col F j from (cols j).1.trans (cols j).2.symm)
  have allf (f : ℤ → ℝ) : tot E f-tot F f=(H E-H F)*(f (s-1)-3*f s+3*f (s+1)-f (s+2)) := by
    let a := f (s-1)-f s; let b := f s-f (s+1)-a
    let c := f (s-1)-3*f s+3*f (s+1)-f (s+2)
    let z := fun (G : I → J → Bool) i j => if hi i && hj j && G i j then (1:ℝ) else 0
    have per (i : I) (j : J) :
        f (row E i+col E j-edgeZ (E i j))-f (row F i+col F j-edgeZ (F i j)) =
        a*d i j + (b*edgeR (hi i))*d i j + (b*edgeR (hj j))*d i j + (z E i j-z F i j)*c := by
      have re : row E i = m+edgeZ (hi i) := (rows i).1
      have rf : row F i = m+edgeZ (hi i) := (rows i).2
      have ce : col E j = n+edgeZ (hj j) := (cols j).1
      have cf : col F j = n+edgeZ (hj j) := (cols j).2
      rw [re,rf,ce,cf]; dsimp [d,z,a,b,c]
      cases h1 : hi i <;> cases h2 : hj j <;> cases h3 : E i j <;> cases h4 : F i j <;>
        simp [edgeZ,edgeR,s] <;> ring_nf
    have rsum : ∑ i,∑ j,(b*edgeR (hi i))*d i j=0 := by simp_rw [← mul_sum,zr,mul_zero]; simp
    have csum : ∑ i,∑ j,(b*edgeR (hj j))*d i j=0 := by
      rw [sum_comm]; simp_rw [← mul_sum,zc,mul_zero]; simp
    have nsum : ∑ i,∑ j,a*d i j=0 := sum_eq_zero fun i _ => by rw [← mul_sum,zr,mul_zero]
    change (∑ i,∑ j,f (row E i+col E j-edgeZ (E i j)))-
      (∑ i,∑ j,f (row F i+col F j-edgeZ (F i j)))=_
    rw [← sum_sub_distrib]; simp_rw [← sum_sub_distrib,per]
    simp only [sum_add_distrib,nsum,rsum,csum,zero_add,← sum_mul,sum_sub_distrib]; rfl
  refine ⟨allf,?_,?_⟩
  · intro a b c
    let f := fun k : ℤ => a*(k:ℝ)^2+b*k+c
    have k0 : f (s-1)-3*f s+3*f (s+1)-f (s+2)=0 := by dsimp [f]; push_cast; ring
    exact sub_eq_zero.mp (by rw [allf f,k0,mul_zero])
  · constructor
    · intro h f
      let cube := fun k : ℤ => (k:ℝ)^3
      have k3 : cube (s-1)-3*cube s+3*cube (s+1)-cube (s+2)= -6 := by dsimp [cube]; push_cast; ring
      have e := allf cube; change tot E cube=tot F cube at h
      rw [h,sub_self,k3] at e
      have zz : H E=H F := by linarith only [e]
      exact sub_eq_zero.mp (by rw [allf f,zz,sub_self,zero_mul])
    · exact fun h => h (fun k : ℤ => (k:ℝ)^3)

end InformationTheory
