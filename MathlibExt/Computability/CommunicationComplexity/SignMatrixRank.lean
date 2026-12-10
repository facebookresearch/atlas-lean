/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Discrepancy
import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral
import MathlibExt.LinearAlgebra.Matrix.RankManifold

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Protocol Discrepancy

/-- **Rank comparison for the two Boolean communication matrices.** For a Boolean function on
nonempty finite input sets, replacing each zero of its real communication matrix by $+1$ and
each one by $-1$ changes its real rank by at most one, the rank of the all-ones matrix.

Source: A. Rao and A. Yehudayoff, *Communication Complexity*, author draft of 2016-02-22,
<https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf>, Chapter 2, Fact 2.4, p. 34. -/
theorem rank_sign_encoding_sub_rank_le_one {X Y : Type*} [Finite X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) :
    let S : Matrix X Y ℝ := fun x y => bitSign (f x y)
    let J : Matrix X Y ℝ := fun _ _ => 1
    |(S.rank : ℤ) - (commMatrix ℝ f).rank| ≤ (J.rank : ℤ) ∧ J.rank = 1 := by
  classical
  let _ := Fintype.ofFinite X
  let M := commMatrix ℝ f
  let S : Matrix X Y ℝ := fun x y => bitSign (f x y)
  let J : Matrix X Y ℝ := fun _ _ => 1
  have eq : S = J - (2 : ℝ) • M := by
    ext x y
    change bitSign (f x y) = 1 - 2 * (if f x y then (1 : ℝ) else 0)
    cases f x y <;> norm_num [bitSign]
  have hr : ((2 : ℝ) • M).rank = M.rank :=
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (by simp)
  have hu := Matrix.rank_sub_le J ((2 : ℝ) • M)
  have hl := Matrix.rank_sub_le J S
  rw [← eq, hr] at hu
  have eq' : J - S = (2 : ℝ) • M := by rw [eq]; abel
  rw [eq', hr] at hl
  change |(S.rank : ℤ) - (M.rank : ℤ)| ≤ (J.rank : ℤ) ∧ J.rank = 1
  refine ⟨abs_le.mpr ⟨by omega, by omega⟩, le_antisymm ?_ ?_⟩
  · have e : J = Matrix.vecMulVec (fun _ : X => (1 : ℝ)) (fun _ : Y => 1) := by
      ext; simp [J, Matrix.vecMulVec]
    rw [e]
    exact Matrix.rank_vecMulVec_le _ _
  · by_contra! h
    have z : J = 0 := (Matrix.rank_eq_zero_iff J).mp (by omega)
    have e := congrFun (congrFun z (Classical.arbitrary X)) (Classical.arbitrary Y)
    norm_num [J] at e

end MathlibExt.Computability.CommunicationComplexity
