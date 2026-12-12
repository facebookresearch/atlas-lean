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
# Residual collision after one label is excluded

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, collision probability and entropy comparisons, pp. 171–172. Vadhan discusses collision
probability as an entropy statistic. The single-label conditioning and exact ordering of its
effects are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DeletedAtomCollisionExtrema
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Collision mass conditional on avoiding one label.** Two independent samples
from the law conditioned to avoid $i$ agree with probability equal to the sum of squares
of the remaining normalized masses. This interpretation requires the avoided atom to
have mass strictly less than one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, collision probability and entropy comparisons, pp. 171–172. Vadhan describes collision
probability for finite sources. Here one specified label is removed before drawing either sample.
-/
noncomputable def residual (p : I → ℝ) (i : I) := ∑ j ∈ univ.erase i,(p j/(1-p i))^2

/-- **Exact ranking of single-label deletions.** Let $S<1$ be a finite law's
collision mass and let every atom have mass below one. The residual after deleting $i$
equals a common upper envelope minus $(1-S)$ times the squared distance of the deleted
odds from $S/(1-S)$. Thus the closest odds maximize the residual and the farthest odds
minimize it, with exact equalities for tied distances. For a positive-mass deletion the
residual exceeds $S$ exactly when its mass is below $2S/(1+S)$. Zero masses are neutral.
The identities also hold for an unnormalized table satisfying the stated conditions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, collision probability and entropy comparisons, pp. 171–172. Vadhan treats collision
probability as a measure of concentration. The conditioning effects, ranking and crossover
threshold for deleting a label are proved here. -/
theorem rank (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) (below : ∀ i, p i < 1)
    (slack : (∑ i, (p i) ^ 2) < 1) :
    let S := ∑ i,(p i)^2; let target := S/(1-S); let odds := fun i ↦ p i/(1-p i)
    (∀ i,residual p i=target-(1-S)*(odds i-target)^2) ∧
      (∀ i j,residual p i≤residual p j ↔ |odds j-target|≤|odds i-target|) ∧
      ∀ i,S<residual p i ↔ 0<p i ∧ p i<2*S/(1+S) := by
  intro S target odds
  have s0 : 0≤S := sum_nonneg fun i _ ↦ sq_nonneg _
  have den : 0<1-S := by change S<1 at slack; linarith
  have form i : residual p i=(S-(p i)^2)/(1-p i)^2 := by
    dsimp [residual]; simp_rw [div_pow,← sum_div]; congr 1
    have h := sum_erase_add univ (fun j ↦ (p j)^2) (mem_univ i); dsimp [S]; linarith
  have quad i : residual p i=target-(1-S)*(odds i-target)^2 := by
    rw [form]; dsimp only [odds,target]; field_simp [den.ne',(sub_pos.mpr (below i)).ne']; ring
  refine ⟨quad,?_,?_⟩
  · intro i j; rw [quad,quad]
    have eq := sq_le_sq₀ (abs_nonneg (odds j-target)) (abs_nonneg (odds i-target))
    rw [sq_abs,sq_abs] at eq; rw [← eq]; constructor
    · intro h; by_contra! no; nlinarith [mul_pos den (sub_pos.mpr no)]
    · intro h; nlinarith [mul_nonneg den.le (sub_nonneg.mpr h)]
  · intro i; rw [form,lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr (below i)))]
    have ps : 0<1+S := by linarith
    rw [lt_div_iff₀ ps]
    have id : S-(p i)^2-S*(1-p i)^2=p i*(2*S-p i*(1+S)) := by ring
    constructor
    · intro h; have z : 0<p i*(2*S-p i*(1+S)) := by linarith
      exact ⟨lt_of_le_of_ne (nn i) (by intro zero; rw [← zero] at z; linarith),by
        have := pos_of_mul_pos_right z (nn i); linarith⟩
    · rintro ⟨nz,lo⟩; have z := mul_pos nz (sub_pos.mpr lo); linarith

end MathlibExt.Probability.DeletedAtomCollisionExtrema
