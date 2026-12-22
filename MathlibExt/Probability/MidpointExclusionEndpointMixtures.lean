/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recovering hidden midpoints from exclusion experiments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk matrices, pp. 35–37. Vadhan propagates row laws by a transition matrix. The
exclusion experiment and inverse using one starting population are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.MidpointExclusionEndpointMixtures
open Finset Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Fit of endpoint observations from exclusion of one midpoint.** The ordinary
endpoint row is the mixture of continuation rows with midpoint weights $p$. Row $i$ of
$D$ is observed conditional on not visiting $i$ at the middle time, not on avoiding it
throughout the trajectory. No probability of retention is included in the observations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk matrices, pp. 35–37. Vadhan propagates finite row laws by a transition
matrix. The midpoint exclusion observation is defined here. -/
def fits (p b : I → ℝ) (P D : Matrix I I ℝ) :=
  (∀ i,0 < p i ∧ p i < 1) ∧ (∑ i,p i)=1 ∧ (∀ i j,0 ≤ P i j) ∧
    (∀ i,(∑ j,P i j)=1) ∧ (∀ j,(∑ i,p i*P i j)=b j) ∧
    ∀ i j,(1-p i)*D i j=b j-p i*P i j

/-- **One starting population identifies both stages from conditional endpoint rows.**
Assume the finite table of midpoint-excluded endpoint distributions is nonsingular. In a
probabilistic fit the hidden midpoint law is strictly positive with no atom one and each
continuation row is a probability law. Multiplying the ordinary endpoint row, scaled by
the number of other midpoint labels, by the inverse excluded table yields the exclusion
masses. Removing these weighted rows from the ordinary row reconstructs all continuations.
Existence is equivalent to checking the resulting single candidate against the fit equations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk matrices, pp. 35–37. Vadhan composes a law with a transition table. The
inverse and compatibility test for hidden midpoints are proved here. -/
theorem recover (b : I → ℝ) (D : Matrix I I ℝ) [Invertible D] :
    let t := fun j ↦ ((Fintype.card I:ℝ)-1)*b j
    let w := t ᵥ* D⁻¹; let p := fun i ↦ 1-w i
    let P : Matrix I I ℝ := fun i j ↦ (b j-w i*D i j)/p i
    (∀ v V,fits v b V D → v=p ∧ V=P) ∧ ((∃ v V,fits v b V D) ↔ fits p b P D) := by
  intro t w p P
  have unique v V (h : fits v b V D) : v=p ∧ V=P := by
    obtain ⟨pos,_,_,_,base,leave⟩ := h; let u := fun i ↦ 1-v i
    have totals : u ᵥ* D=t := by
      funext j; change (∑ i,(1-v i)*D i j)=((Fintype.card I:ℝ)-1)*b j
      simp_rw [leave,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,base]; ring
    have uw : u=w := by dsimp only [w]; rw [← totals,vecMul_vecMul,mul_inv_of_invertible,vecMul_one]
    have vp : v=p := by funext i; dsimp only [p]; rw [← uw]; dsimp only [u]; ring
    refine ⟨vp,?_⟩; ext i j; dsimp only [P]; rw [← vp,← uw]
    apply (eq_div_iff (pos i).1.ne').mpr; dsimp only [u]; linear_combination leave i j
  refine ⟨unique,⟨?_,fun h ↦ ⟨_,_,h⟩⟩⟩
  rintro ⟨v,V,h⟩; obtain ⟨rfl,rfl⟩ := unique v V h; exact h

end MathlibExt.Probability.MidpointExclusionEndpointMixtures
