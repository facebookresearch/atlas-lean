/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace InformationTheory

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
/-- **Five distinct probe gains identify a covariance floor despite one bad pair; four do not.**
For $n$ named probes the off-diagonal response at $i,j$ is $b+a_i a_j$, with a common real
floor and real gains. One unordered pair may be arbitrarily corrupted; competing explanations
need not discard the same pair. At five probes with pairwise distinct reference gains, every
explanation has the same floor. At four probes two different positive floors and two positive
gain vectors can yield the same corrupted table, even with all four reference gains distinct.
No diagonal variances are observed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.16, p. 667, concerns covariance estimation.
Proved here: the sharp four-versus-five threshold for identifying a common floor after one fault.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem faulted_covariance_offset_threshold :
    let fit := fun {n : ℕ} (a : Fin n → ℝ) b (v : Fin n → Fin n → ℝ) => ∃ i j : Fin n,
      ∀ u w,u≠w → ¬((u=i ∧ w=j) ∨ (u=j ∧ w=i)) → v u w=b+a u*a w
    (∀ (a A : Fin 5 → ℝ) (b B : ℝ) (v : Fin 5 → Fin 5 → ℝ),Function.Injective a →
      fit a b v → fit A B v → b=B) ∧
      ∃ (a A : Fin 4 → ℝ) (v : Fin 4 → Fin 4 → ℝ),Function.Injective a ∧
        (∀ i,0<a i ∧ 0<A i) ∧ fit a 1 v ∧ fit A 2 v := by
  intro fit; constructor
  · intro a A b B v inj ref alt; obtain ⟨i,j,first⟩ := ref; obtain ⟨k,l,second⟩ := alt
    let live := fun u w : Fin 5 => u≠w ∧ ¬((u=i ∧ w=j) ∨ (u=j ∧ w=i)) ∧
      ¬((u=k ∧ w=l) ∨ (u=l ∧ w=k))
    have cycle : ∃ p q r s : Fin 5,p≠r ∧ q≠s ∧ live p q ∧ live r s ∧ live p s ∧ live r q := by
      clear first second; dsimp only [live]; clear live; revert i j k l; decide
    obtain ⟨p,q,r,s,pr,qs,x,y,z,t⟩ := cycle
    have match' u w (h : live u w) : b+a u*a w=B+A u*A w :=
      (first u w h.1 h.2.1).symm.trans (second u w h.1 h.2.2)
    let h := b-B
    have e u w (ok : live u w) : A u*A w=h+a u*a w := by
      dsimp only [h]; linarith only [match' u w ok]
    have square : (A p*A q)*(A r*A s)=(A p*A s)*(A r*A q) := by ring
    rw [e p q x,e r s y,e p s z,e r q t] at square
    have zero : (b-B)*((a p-a r)*(a q-a s))=0 := by
      dsimp only [h] at square; linear_combination square
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right
      (mul_ne_zero (sub_ne_zero.mpr (inj.ne pr)) (sub_ne_zero.mpr (inj.ne qs))))
  · let a : Fin 4 → ℝ := ![1,2,3,4]; let s := Real.sqrt (2/5)
    let A : Fin 4 → ℝ := ![s,1/s,2/s,3/s]
    let v := fun u w : Fin 4 => if (u=1 ∧ w=3) ∨ (u=3 ∧ w=1) then 2+A u*A w else 1+a u*a w
    have sp : 0<s := Real.sqrt_pos.mpr (by norm_num)
    have sq : s^2=2/5 := Real.sq_sqrt (by norm_num)
    refine ⟨a,A,v,?_,?_,⟨1,3,?_⟩,⟨2,3,?_⟩⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [a]
    · intro i; fin_cases i <;> dsimp [a,A] <;> constructor <;> positivity
    · intro u w _ good; simp [v,good]
    · intro i j ne good; fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact (good (by decide)).elim | norm_num [v,a,A]
      all_goals field_simp [sp.ne']; nlinarith only [sq]

end InformationTheory
