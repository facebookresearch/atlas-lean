/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private theorem prefixVariation (f : ℕ → ℝ) (n : ℕ) :
    (∑ i∈range n,|f i|)≤2*∑ i∈range n,|∑ j∈range (i+1),f j| := by
  let P := fun i => ∑ j∈range i,f j
  have step i : |f i|≤|P (i+1)|+|P i| := by
    have h : P (i+1)-P i=f i := by dsimp only [P]; rw [sum_range_succ]; ring
    rw [←h]; exact abs_sub _ _
  have z := sum_le_sum (s:=range n) (fun i _ => step i); rw [sum_add_distrib] at z
  have a := sum_range_succ (fun i => |P i|) n
  have b := sum_range_succ' (fun i => |P i|) n
  have zero : P 0=0 := by simp [P]
  rw [zero,abs_zero,add_zero] at b
  change _≤2*∑ i∈range n,|P (i+1)|; linarith only [z,a,b,abs_nonneg (P n)]

/-- **Two within-gap marks retain a sharp fraction of a gap clock's directional signal.**
Consecutive gaps of integer lengths $n,n-1,\ldots,1$ have joint masses $w_{ij}$, indexed
from the longest gap. Place a mark in each gap: each possible pair of tick positions earns
the mass of that gap pair. Only the two marked positions are read, not the lengths.
Write $D$ for the absolute sum of forward-minus-reverse gap masses, and $A$ for the
corresponding absolute sum over marked positions. These are raw masses: the marked table
is not renormalized after counting positions. Always $D\le 4A$, even for a signed table.
With three possible lengths and equal row and column marginals, $D=3A$ exactly. With
four lengths even strictly positive stationary laws of equal marginals can attain $D=4A$
with positive signal, and all their marked asymmetry can be confined to a single unordered
pair of positions. Thus the three-length identity does not extend to larger supports.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent position choices
conditional on the two gap lengths. The directional bound and sharp three- and four-length
comparisons are proved here. -/
theorem paired_mark_directional_visibility :
    let d := fun (w : ℕ → ℕ → ℝ) i j => w i j-w j i
    let marks := fun (w : ℕ → ℕ → ℝ) (a b : ℕ) => ∑ i∈range a,∑ j∈range b,d w i j
    let D := fun w n => ∑ i∈range n,∑ j∈range n,|d w i j|
    let A := fun w n => ∑ i∈range n,∑ j∈range n,|marks w (i+1) (j+1)|
    (∀ w n,D w n≤4*A w n) ∧
      (∀ w : ℕ → ℕ → ℝ,(∀ i<3,(∑ j∈range 3,w i j)=∑ j∈range 3,w j i) → D w 3=3*A w 3) ∧
      ∀ s ∈ Set.Ioo (0:ℝ) (1/16),∃ w : ℕ → ℕ → ℝ,(∀ i<4,∀ j<4,0<w i j) ∧
        (∀ i<4,(∑ j∈range 4,w i j)=1/4 ∧ (∑ j∈range 4,w j i)=1/4) ∧
        D w 4=16*s ∧ A w 4=4*s ∧
        ∀ i<4,∀ j<4,(marks w (i+1) (j+1)≠0 ↔ (i=0 ∧ j=2) ∨ (i=2 ∧ j=0)) := by
  intro d marks D A
  constructor
  · intro w n
    let row := fun i b => ∑ j∈range (b+1),d w i j
    have r := sum_le_sum (s:=range n) fun i _ => prefixVariation (d w i) n
    change (D w n)≤∑ i∈range n,2*∑ j∈range n,|row i j| at r
    rw [←mul_sum] at r
    have rr : (∑ i∈range n,∑ j∈range n,|row i j|)=∑ j∈range n,∑ i∈range n,|row i j| := sum_comm
    rw [rr] at r
    have c := sum_le_sum (s:=range n) fun j _ => prefixVariation (fun i => row i j) n
    change (∑ j∈range n,∑ i∈range n,|row i j|)≤∑ j∈range n,2*∑ i∈range n,|marks w (i+1) (j+1)| at c
    rw [←mul_sum] at c
    have m : (∑ j∈range n,∑ i∈range n,|marks w (i+1) (j+1)|)=A w n := sum_comm
    rw [m] at c; linarith only [r,c]
  constructor
  · intro w h
    have x := h 0 (by decide); have y := h 1 (by decide)
    simp only [sum_range_succ,sum_range_zero,zero_add] at x y
    let v := w 0 1-w 1 0
    have a : w 0 2=w 2 0-v := by dsimp only [v]; linarith
    have b : w 1 2=w 2 1+v := by dsimp only [v]; linarith
    have c : w 0 1=w 1 0+v := by dsimp only [v]; ring
    dsimp only [D,A,marks,d]; simp only [sum_range_succ,sum_range_zero,zero_add,sub_self,abs_zero]
    rw [a,b,c]; ring_nf; simp [abs_neg]
  · intro s box
    let u : ℕ → ℝ := fun i => if i=0 then 1 else if i=1 then -1 else 0
    let v : ℕ → ℝ := fun i => if i=2 then 1 else if i=3 then -1 else 0
    let w := fun i j => (1/16:ℝ)+s*(u i*v j-v i*u j)
    have uv : (∑ i∈range 4,u i)=0 ∧ (∑ i∈range 4,v i)=0 := by norm_num [sum_range_succ,u,v]
    have part i j : d w i j=2*s*(u i*v j-v i*u j) := by dsimp only [d,w]; ring
    refine ⟨w,?_,?_,?_,?_,?_⟩
    · intro i hi j hj; interval_cases i <;> interval_cases j <;>
        norm_num [w,u,v] <;> linarith [box.1,box.2]
    · intro i _; constructor
      · dsimp only [w]; rw [sum_add_distrib,←mul_sum,sum_sub_distrib,←mul_sum,←mul_sum,uv.1,uv.2]
        norm_num
      · dsimp only [w]; rw [sum_add_distrib,←mul_sum,sum_sub_distrib,←sum_mul,←sum_mul,uv.1,uv.2]
        norm_num
    · dsimp only [D]; simp_rw [part]; norm_num [sum_range_succ,u,v,abs_mul,abs_of_pos box.1]; ring
    · dsimp only [A,marks]; simp_rw [part]
      norm_num [sum_range_succ,u,v,abs_mul,abs_of_pos box.1]; ring
    · intro i hi j hj; dsimp only [marks]; simp_rw [part]; interval_cases i <;> interval_cases j <;>
        norm_num [sum_range_succ,u,v,box.1.ne']

end MathlibExt.Probability
