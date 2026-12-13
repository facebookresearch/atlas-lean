/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Three five-level readings with symmetric marginals have a four-region balance frontier.**
Mix triples on $\{-2,-1,0,1,2\}$, then apply an independent uniform cyclic shift and
common fair sign. Each resulting coordinate has the same symmetric law. Write $a,b$
for the expected numbers of magnitudes one and two per triple. The least squared-sum
expectation is the maximum of four explicit affine functions, so zero fluctuation
is possible precisely inside their common nonpositive region. Symmetrizing loses no
candidate cost since neither the counts nor the squared sum change.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.14, p. 37, asks about variances on a finite law. The sharp
three-reading variance minimum with prescribed marginals is proved here. -/
theorem five_level_triple_balance (a b : ℝ) (pa : 0 ≤ a) (pb : 0 ≤ b) (cap : a + b ≤ 3) :
    let T := Fin 5 × Fin 5 × Fin 5
    let X := fun i : Fin 5 => (i.val:ℤ)-2
    let N := fun (k : ℤ) (t : T) =>
      (if |X t.1|=k then (1:ℤ) else 0)+(if |X t.2.1|=k then 1 else 0)+
        (if |X t.2.2|=k then 1 else 0)
    let Q := fun t : T => (X t.1+X t.2.1+X t.2.2)^2
    let E := fun (p : T → ℝ) (f : T → ℤ) => ∑ t,p t*(f t:ℝ)
    let H := max (max 0 (a-2)) (max (a+2*b-4) (a+4*b-8))
    IsLeast {v | ∃ p : T → ℝ,(∀ t,0≤p t) ∧ (∑ t,p t)=1 ∧
      E p (N 1)=a ∧ E p (N 2)=b ∧ E p Q=v} H := by
  classical
  intro T X N Q E H
  have cert : ∀ t : T,0≤Q t ∧ N 1 t-2≤Q t ∧ N 1 t+2*N 2 t-4≤Q t ∧ N 1 t+4*N 2 t-8≤Q t := by
    rintro ⟨i,j,k⟩; fin_cases i <;> revert j k <;> decide
  have lower p (nn : ∀ t,0≤p t) (u : ∑ t,p t=1)
      (ea : E p (N 1)=a) (eb : E p (N 2)=b) : H≤E p Q := by
    have transfer (c d z : ℤ) (h : ∀ t,c*N 1 t+d*N 2 t+z≤Q t) : c*a+d*b+z≤E p Q := by
      have eq t : p t*((c*N 1 t+d*N 2 t+z:ℤ):ℝ)=
          c*(p t*(N 1 t:ℝ))+d*(p t*(N 2 t:ℝ))+z*p t := by push_cast; ring
      have le := sum_le_sum (s := univ) fun t _ =>
        mul_le_mul_of_nonneg_left
          (show ((c*N 1 t+d*N 2 t+z:ℤ):ℝ)≤Q t by exact_mod_cast h t) (nn t)
      simp_rw [eq] at le; rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,u] at le
      change c*E p (N 1)+d*E p (N 2)+z*1≤E p Q at le; simpa [ea,eb] using le
    apply max_le <;> apply max_le
    · simpa using transfer 0 0 0 (by simpa using fun t => (cert t).1)
    · simpa [sub_eq_add_neg] using transfer 1 0 (-2)
        (by simpa [sub_eq_add_neg] using fun t => (cert t).2.1)
    · simpa [sub_eq_add_neg] using transfer 1 2 (-4)
        (by simpa [sub_eq_add_neg] using fun t => (cert t).2.2.1)
    · simpa [sub_eq_add_neg] using transfer 1 4 (-8)
        (by simpa [sub_eq_add_neg] using fun t => (cert t).2.2.2)
  let T0 := ((2,2,2) : T); let A := ((1,3,2) : T); let B := ((0,4,2) : T)
  let C := ((3,3,0) : T); let D := ((3,3,1) : T); let F := ((4,4,0) : T); let G := ((4,0,3) : T)
  have attain (i j k : T) (u v w : ℝ) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) (tot : u+v+w=1)
      (m1 : u*N 1 i+v*N 1 j+w*N 1 k=a) (m2 : u*N 2 i+v*N 2 j+w*N 2 k=b)
      (cost : u*Q i+v*Q j+w*Q k=H) :
        ∃ p : T → ℝ,(∀ t,0≤p t) ∧ (∑ t,p t)=1 ∧
          E p (N 1)=a ∧ E p (N 2)=b ∧ E p Q=H := by
    let p := fun t => (if i=t then u else 0)+(if j=t then v else 0)+(if k=t then w else 0)
    have avg f : E p f=u*f i+v*f j+w*f k := by simp [E,p,add_mul,ite_mul,sum_add_distrib]
    exact ⟨p,fun t => by dsimp only [p]; split_ifs <;> linarith,
      by simpa [p,sum_add_distrib] using tot,
      (avg _).trans m1,(avg _).trans m2,(avg _).trans cost⟩
  constructor
  · change ∃ p : T → ℝ, _
    by_cases top : 2≤b
    · have val : H=a+4*b-8 := by
        apply le_antisymm
        · apply max_le <;> apply max_le <;> linarith only [pa,pb,cap,top]
        · exact (le_max_right _ _).trans (le_max_right _ _)
      apply attain B G F (3-a-b) a (b-2) <;>
        norm_num [val,X,N,Q,T0,A,B,C,D,F,G] <;> linarith only [pa,pb,cap,top]
    by_cases side : 2≤a
    · have val : H=a-2 := by
        apply le_antisymm
        · apply max_le <;> apply max_le <;> linarith only [pa,pb,cap,top,side]
        · exact (le_max_right _ _).trans (le_max_left _ _)
      apply attain A C D (3-a-b) b (a-2) <;>
        norm_num [val,X,N,Q,T0,A,B,C,D,F,G] <;> linarith only [pa,pb,cap,top,side]
    by_cases mid : 4≤a+2*b
    · have val : H=a+2*b-4 := by
        apply le_antisymm
        · apply max_le <;> apply max_le <;> linarith only [pa,pb,cap,top,side,mid]
        · exact (le_max_left _ _).trans (le_max_right _ _)
      apply attain B G C (3-a-b) (a+2*b-4) (2-b) <;>
        norm_num [val,X,N,Q,T0,A,B,C,D,F,G] <;> linarith only [pa,pb,cap,top,side,mid]
    by_cases cut : 2*b≤a
    · have val : H=0 := by
        apply le_antisymm
        · apply max_le <;> apply max_le <;> linarith only [pa,pb,cap,top,side,mid,cut]
        · exact (le_max_left _ _).trans (le_max_left _ _)
      apply attain T0 A C (1-a/2) (a/2-b) b <;>
        norm_num [val,X,N,Q,T0,A,B,C,D,F,G] <;> linarith only [pa,pb,cap,top,side,mid,cut]
    · have val : H=0 := by
        apply le_antisymm
        · apply max_le <;> apply max_le <;> linarith only [pa,pb,cap,top,side,mid,cut]
        · exact (le_max_left _ _).trans (le_max_left _ _)
      apply attain T0 B C (1-a/4-b/2) (b/2-a/4) (a/2) <;>
        norm_num [val,X,N,Q,T0,A,B,C,D,F,G] <;> linarith only [pa,pb,cap,top,side,mid,cut]
  · rintro v ⟨p,nn,u,ea,eb,rfl⟩; exact lower p nn u ea eb

end MathlibExt.Probability
