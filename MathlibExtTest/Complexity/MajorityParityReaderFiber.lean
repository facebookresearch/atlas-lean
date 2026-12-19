/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MajorityParityReaderFiber
import Mathlib.Tactic

-- True rates 1/4, 1/2, 3/4 versus a different all-positive triple
-- containing 3/5. Construct the other two roots, rather than invoking
-- the fiber theorem. Their product times 3/5 changes, so degree three
-- distinguishes what degrees one and two cannot.
example :
    let M := fun (x y z : ℝ) (k : ℕ) => x^k+y^k+z^k-(x*y*z)^k
    ∃ x y : ℝ,0<x ∧ x<y ∧ y<1 ∧ (∀ k∈[1,2],M x y (3/5) k=M (1/4) (1/2) (3/4) k) ∧
      M x y (3/5) 3≠M (1/4) (1/2) (3/4) 3 := by
  intro M; let d : ℝ := Real.sqrt (6533/27848)
  have sq : d^2=6533/27848 := Real.sq_sqrt (by norm_num)
  have pos : 0<d := Real.sqrt_pos.2 (by norm_num)
  have small : d<1/2 := by
    by_contra! h; nlinarith only [sq,mul_self_le_mul_self (by norm_num) h]
  let x := (105/118-d)/2; let y := (105/118+d)/2
  have su : x+y=105/118 := by dsimp [x,y]; ring
  have pr : x*y=263/1888 := by dsimp [x,y]; linear_combination -sq/4
  have s2 : x^2+y^2=(105/118)^2-2*(263/1888) := by rw [←su,←pr]; ring
  have s3 : x^3+y^3=(105/118)^3-3*(263/1888)*(105/118) := by rw [←su,←pr]; ring
  refine ⟨x,y,by dsimp [x]; linarith,by dsimp [x,y]; linarith,by dsimp [y]; linarith,?_,?_⟩
  · intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl
    · dsimp only [M]; rw [pow_one,pow_one,pow_one,pow_one,su,pr]; norm_num
    · dsimp only [M]; rw [s2,pr]; norm_num
  · dsimp only [M]; rw [s3,pr]; norm_num
