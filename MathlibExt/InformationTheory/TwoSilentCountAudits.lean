/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace InformationTheory

/-- **Two unbiased triple-count audits put a sharp cap on selection distortion at any third bias.**
In three independent trials of common success probability $t$, keep a count $j$ with
probability $g_j$ between zero and one. The signed audit is the covariance of the count
with retention, divided by $3t(1-t)$. Conditioning on one trial gives the quadratic $D$
below, the binomial average of three adjacent changes in acceptance. Suppose the signed
audit vanishes at two known distinct interior probabilities $x<y$. Its greatest absolute
value at any interior $z$ is $|(z-x)(z-y)|$ divided by the range of four prescribed
cumulative changes. This bound is attained by one physical acceptance table simultaneously
at all test probabilities, not by a different table per audit.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, uses independent Bernoulli outputs.
Proved here: the simultaneous sharp bias envelope after two silent selection audits.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_silent_count_audits (x y : ℝ) (box : 0 < x ∧ x < y ∧ y < 1) :
    let D := fun (g : Fin 4 → ℝ) t => (1-t)^2*(g 1-g 0)+2*t*(1-t)*(g 2-g 1)+t^2*(g 3-g 2)
    let v : Fin 4 → ℝ := ![0,x*y,2*x*y-(x+y)/2,3*x*y+1-3*(x+y)/2]
    let lo := min (min (v 0) (v 1)) (min (v 2) (v 3))
    let hi := max (max (v 0) (v 1)) (max (v 2) (v 3))
    let ok := fun g => (∀ i,g i∈Set.Icc (0:ℝ) 1) ∧ D g x=0 ∧ D g y=0
    ∃ g,ok g ∧ ∀ z∈Set.Ioo (0:ℝ) 1,|D g z|=|(z-x)*(z-y)|/(hi-lo) ∧
      ∀ G,ok G → |D G z|≤|D g z| := by
  intro D v lo hi ok; obtain ⟨xp,xy,yu⟩ := box
  have interval i : lo≤v i ∧ v i≤hi := by
    fin_cases i <;> dsimp only [lo,hi] <;> constructor <;> grind [min_le_left,min_le_right,
      le_max_left,le_max_right]
  have mid : v 0<v 1 := (mul_pos xp (xp.trans xy) : 0<x*y)
  have span := sub_pos.mpr (((interval 0).1.trans_lt mid).trans_le (interval 1).2)
  let g := fun i => (v i-lo)/(hi-lo)
  have sharp t : D g t=(t-x)*(t-y)/(hi-lo) := by
    dsimp only [D,g]; field_simp [span.ne']; dsimp [v]; ring
  refine ⟨g,⟨fun i => ⟨div_nonneg (sub_nonneg.mpr (interval i).1) span.le,
    (div_le_one span).mpr (by linarith only [(interval i).2])⟩,by simp [sharp],by simp [sharp]⟩,?_⟩
  intro z _; rw [sharp,abs_div,abs_of_pos span]; refine ⟨rfl,?_⟩; intro G h
  let A := G 3-3*G 2+3*G 1-G 0
  have quad t : D G t=A*(t-x)*(t-y) := by
    have l := h.2.1; have r := h.2.2; dsimp only [D] at l r ⊢; dsimp only [A]
    apply mul_left_cancel₀ (sub_ne_zero.mpr xy.ne); linear_combination (t-y)*l+(x-t)*r
  have coeff : ∀ i,G i=G 0+A*v i := by
    have c0:=quad 0; have c1:=quad 1; dsimp [D] at c0 c1
    intro i; fin_cases i <;> dsimp [v] <;> dsimp only [A] at * <;> linarith only [c0,c1]
  have L : ∃ i,v i=lo := by
    dsimp only [lo]; rcases min_cases (v 0) (v 1) with a|a <;>
      rcases min_cases (v 2) (v 3) with b|b <;>
      rcases min_cases (min (v 0) (v 1)) (min (v 2) (v 3)) with c|c
    all_goals first | exact ⟨0,(c.1.trans a.1).symm⟩ | exact ⟨1,(c.1.trans a.1).symm⟩
                    | exact ⟨2,(c.1.trans b.1).symm⟩ | exact ⟨3,(c.1.trans b.1).symm⟩
  have H : ∃ i,v i=hi := by
    dsimp only [hi]; rcases max_cases (v 0) (v 1) with a|a <;>
      rcases max_cases (v 2) (v 3) with b|b <;>
      rcases max_cases (max (v 0) (v 1)) (max (v 2) (v 3)) with c|c
    all_goals first | exact ⟨0,(c.1.trans a.1).symm⟩ | exact ⟨1,(c.1.trans a.1).symm⟩
                    | exact ⟨2,(c.1.trans b.1).symm⟩ | exact ⟨3,(c.1.trans b.1).symm⟩
  obtain ⟨i,il⟩ := L; obtain ⟨j,jh⟩ := H
  have e := coeff i; have f := coeff j; rw [il] at e; rw [jh] at f
  have bound : |A|≤1/(hi-lo) := by
    apply abs_le.mpr; constructor
    · rw [←neg_div]; apply (div_le_iff₀ span).mpr; nlinarith only [e,f,(h.1 i).2,(h.1 j).1]
    · apply (le_div_iff₀ span).mpr; nlinarith only [e,f,(h.1 i).1,(h.1 j).2]
  rw [quad, mul_assoc,abs_mul]; calc
    _ ≤ (1/(hi-lo))*|(z-x)*(z-y)| := mul_le_mul_of_nonneg_right bound (abs_nonneg _)
    _ = _ := by ring

end InformationTheory
