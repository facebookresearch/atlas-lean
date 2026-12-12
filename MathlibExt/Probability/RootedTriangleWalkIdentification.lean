/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Positive transition tables from rooted triangular paths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and transition matrices, pp. 35–37. Vadhan describes random walks and
transition matrices. The rooted closed-path measurements and uniqueness from positivity are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.RootedTriangleWalkIdentification
open Finset

/-- **Unconditioned mass of one rooted three-step loop.** From the fixed root
visit the two recorded intermediate states in order and then return to the root. Repeated
states are retained, and the probabilities are not normalized among successful returns.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and transition matrices, pp. 35–37. Vadhan describes transitions of finite
walks. The rooted triangular observation is defined here. -/
def loopMass {I : Type*} (P : I → I → ℝ) (o i j : I) := P o i*P i j*P j o

/-- **Rooted triangular path masses determine a strictly positive kernel.**
From the loop at the root recover its one-step holding probability. The loops with one
intermediate root then determine each two-step return product. For a second positive table
to give the same observations it must differ by a positive diagonal change of scale fixed
at the root. Conversely every such change leaves the measurements unchanged. When both
tables have rows of total mass one, no nonconstant scaling is possible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and transition matrices, pp. 35–37. Vadhan uses finite transition matrices.
The rooted measurements, diagonal ambiguity and stochastic uniqueness are proved here. -/
theorem identify {I : Type*} [Fintype I] (o : I) (P Q : I → I → ℝ)
    (p : ∀ i j, 0 < P i j) (q : ∀ i j, 0 < Q i j) :
    (loopMass P o=loopMass Q o ↔ ∃ h : I → ℝ,h o=1 ∧ (∀ i,0 < h i) ∧
      ∀ i j,Q i j*h i=P i j*h j) ∧
      ((∀ i,(∑ j,P i j)=1) → (∀ i,(∑ j,Q i j)=1) → loopMass P o=loopMass Q o → P=Q) := by
  classical
  let _ : Nonempty I := ⟨o⟩
  have gauge : loopMass P o=loopMass Q o ↔ ∃ h : I → ℝ,h o=1 ∧ (∀ i,0 < h i) ∧
      ∀ i j,Q i j*h i=P i j*h j := by
    constructor
    · intro obs
      have tri i j := congrFun (congrFun obs i) j
      have root : P o o=Q o o := by
        have e := tri o o; dsimp [loopMass] at e
        have fac : (P o o-Q o o)*((P o o)^2+P o o*Q o o+(Q o o)^2)=0 := by linear_combination e
        have gt : 0 < (P o o)^2+P o o*Q o o+(Q o o)^2 := by positivity [p o o,q o o]
        exact sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right gt.ne')
      have pair j : P o j*P j o=Q o j*Q j o := by
        have e := tri j o; dsimp [loopMass] at e; rw [root] at e
        exact mul_right_cancel₀ (q o o).ne' e
      refine ⟨fun i ↦ Q o i/P o i,by dsimp; rw [root,div_self (q o o).ne'],
        fun i ↦ div_pos (q ..) (p ..),?_⟩
      intro i j; have e := tri i j; dsimp [loopMass] at e
      field_simp [(p o i).ne',(p o j).ne']; apply mul_right_cancel₀ (q j o).ne'
      linear_combination -(P o j)*e+(P o i*P i j)*(pair j)
    · rintro ⟨h,_,pos,eq⟩; funext i j; dsimp [loopMass]
      have rep a b : Q a b=P a b*h b/h a := (eq_div_iff (pos a).ne').mpr (eq a b)
      rw [rep o i,rep i j,rep j o]; field_simp [(pos o).ne',(pos i).ne',(pos j).ne']
  refine ⟨gauge,?_⟩; intro ps qs obs; obtain ⟨h,_,hp,eq⟩ := gauge.mp obs
  obtain ⟨k,_,mx⟩ := exists_mem_eq_sup' (s := (univ : Finset I)) univ_nonempty h
  have le i : h i ≤ h k := mx ▸ le_sup' h (mem_univ i)
  have harmonic : (∑ j,P k j*h j)=∑ j,P k j*h k := by
    simp_rw [← eq]; rw [← sum_mul,← sum_mul,ps,qs]
  have each := (sum_eq_sum_iff_of_le (s := univ)
    (fun j _ ↦ mul_le_mul_of_nonneg_left (le j) (p k j).le)).mp harmonic
  have flat i := mul_left_cancel₀ (p k i).ne' (each i (mem_univ i))
  funext i j; have e := eq i j; rw [flat i,flat j] at e
  exact (mul_right_cancel₀ (hp k).ne' e).symm

end MathlibExt.Probability.RootedTriangleWalkIdentification
