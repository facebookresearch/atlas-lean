/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DistinctTripleStreakFiber
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Condition on the last two distinct letters. For each possible missing
-- letter the next mark forces that letter. Check both cyclic orientations,
-- using six conditional powers, for arbitrarily long runs of marks.
example (a b c : ℝ) (unit : a+b+c=1) :
    let turn := fun (x y z : ℝ) (v : ℝ × ℝ × ℝ) => (x*v.2.1,y*v.2.2,z*v.1)
    let path := fun x y z (n : ℕ) =>
      Nat.rec (motive := fun _ => ℝ × ℝ × ℝ) (1,1,1) (fun _ => turn x y z) n
    let total := fun k =>
      let v := path a b c k; let w := path a c b k
      a*b*c*(v.1+v.2.1+v.2.2+w.1+w.2.1+w.2.2)
    ∀ j : ℕ,total (3*j)=6*(a*b*c)^(j+1) ∧ total (3*j+1)=2*(a*b*c)^(j+1) ∧
      total (3*j+2)=2*(a*b*c)^(j+1)*(a*b+b*c+c*a) := by
  intro turn path total
  have cycle x y z (n : ℕ) : path x y z (n+3)=
      ((x*y*z)*(path x y z n).1,(x*y*z)*(path x y z n).2.1,(x*y*z)*(path x y z n).2.2) := by
    change turn _ _ _ (turn _ _ _ (turn _ _ _ (path x y z n)))=_
    dsimp only [turn]; congr 1 <;> ring
  have period n : total (n+3)=a*b*c*total n := by dsimp only [total]; rw [cycle,cycle]; ring
  intro j; induction j with
  | zero =>
    have zero x y z : path x y z 0=(1,1,1) := rfl
    have one x y z : path x y z 1=turn x y z (1,1,1) := rfl
    have two x y z : path x y z 2=turn x y z (turn x y z (1,1,1)) := rfl
    simp only [Nat.mul_zero,Nat.zero_add,total,zero,one,two,turn,pow_one]; refine ⟨by ring,?_,by ring⟩; linear_combination 2*a*b*c*unit
  | succ j ih =>
    obtain ⟨l,m,r⟩ := ih
    rw [show 3*(j+1)=3*j+3 by omega,show 3*j+3+1=3*j+1+3 by omega,
      show 3*j+3+2=3*j+2+3 by omega,period (3*j),period (3*j+1),period (3*j+2),l,m,r,pow_succ _ (j+1)]
    exact ⟨by ring,by ring,by ring⟩
