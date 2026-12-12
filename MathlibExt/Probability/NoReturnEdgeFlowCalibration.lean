/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Triple reversal for walks suppressing immediate returns

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan models finite walks by transition
probabilities. The resampling rule and edge-flow calibration for forbidden immediate returns are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.NoReturnEdgeFlowCalibration
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Resampled turn law with the incoming site forbidden.** For an incoming
edge from $i$ to $j$, draw from the row at $j$ conditional on not returning to $i$.
The row must assign less than unit mass to the forbidden site.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan describes finite transition probabilities.
This resampled turn law is defined here. -/
noncomputable def turn (P : I → I → ℝ) (i j k : I) :=
  if k=i then 0 else P j k/(1-P j i)

/-- **Triple symmetry fixes the incoming edge profile at each vertex.** In a
finite walk with stochastic rows and no unit entry, give symmetric nonnegative masses to
oriented edges, zero on unsupported incoming choices. A turn and its reversed turn have
equal mass precisely when at each middle vertex the incoming masses are proportional to
its out-neighbor probabilities times their complements. Every such symmetric table is
stationary under the turn update. Zero edge masses and unused components are allowed;
normalizing a nonzero table gives a stationary probability law on oriented edges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan models finite walks by transition matrices.
The triple symmetry criterion and its stationarity consequence are proved here. -/
theorem calibrate (P H : I → I → ℝ) (p : ∀ j i, P j i ∈ Set.Ico (0 : ℝ) 1)
    (sum : ∀ j, (∑ i, P j i) = 1) (nn : ∀ i j, 0 ≤ H i j) (sym : ∀ i j, H i j = H j i)
    (supp : ∀ i j, P j i = 0 → H i j = 0) :
    let flip := ∀ i j k,H i j*turn P i j k=H k j*turn P k j i
    (∀ i j,(∑ k,turn P i j k)=1) ∧
      (flip ↔ ∃ w : I → ℝ,(∀ j,0 ≤ w j) ∧ ∀ i j,H i j=w j*P j i*(1-P j i)) ∧
      (flip → ∀ j k,(∑ i,H i j*turn P i j k)=H j k) := by
  classical
  intro flip
  have rows (i j : I) : (∑ k,turn P i j k)=1 := by
    have cell k : turn P i j k=(P j k-(if i=k then P j i else 0))/(1-P j i) := by
      by_cases e : i=k <;> simp [turn,e,Ne.symm]
    simp_rw [cell]; rw [← sum_div,sum_sub_distrib,sum_ite_eq,ite_eq_left (mem_univ i),sum,
      div_self (sub_pos.mpr (p j i).2).ne']
  refine ⟨rows,⟨?_,?_⟩,?_⟩
  · intro h; have has j : ∃ i,0 < P j i := by
      by_contra! no; have z i := le_antisymm (no i) (p j i).1
      have e := sum j; simp [z] at e
    choose a ha using has
    let w := fun j ↦ H (a j) j/(P j (a j)*(1-P j (a j)))
    have pos j := mul_pos (ha j) (sub_pos.mpr (p j (a j)).2)
    refine ⟨w,fun j ↦ div_nonneg (nn _ _) (pos j).le,?_⟩; intro i j
    by_cases eq : i=a j
    · subst i; dsimp only [w]; rw [mul_assoc,div_mul_cancel₀ _ (pos j).ne']
    · by_cases z : P j i=0; · simp [z,supp i j z]
      have e := h i j (a j); simp only [turn,ite_eq_right eq,ite_eq_right (Ne.symm eq)] at e
      have t : 1-P j i≠0 := (sub_pos.mpr (p j i).2).ne'
      have u : 1-P j (a j)≠0 := (sub_pos.mpr (p j (a j)).2).ne'
      field_simp [t,u] at e; dsimp only [w]; field_simp [(ha j).ne',u]; linear_combination e
  · rintro ⟨w,_,e⟩ i j k; by_cases eq : i=k; · subst k; rfl
    rw [e,e]; simp only [turn,ite_eq_right eq,ite_eq_right (Ne.symm eq)]
    field_simp [(sub_pos.mpr (p j k).2).ne',(sub_pos.mpr (p j i).2).ne']
  · intro h j k; simp_rw [h _ j k,← mul_sum,rows,mul_one]; exact sym k j

end MathlibExt.Probability.NoReturnEdgeFlowCalibration
