/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GeometricTieResolutionInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (r s : ℝ) (hr : r∈Set.Ioo (0:ℝ) 1) (hs : s∈Set.Ioo (0:ℝ) 1) :
    let m := fun t : ℝ => fun n : ℕ => (1-t)*t^n
    (∑' n,m r n*m s n)=2/5 →
    (∑' n,(m r (2*n)+m r (2*n+1))*(m s (2*n)+m s (2*n+1)))=24/35 →
    r=1/2 ∨ r=1/3 := by
  intro m fine coarse
  obtain ⟨_,_,prod,sum,_⟩ := geometric_tie_resolution_inverse r s hr hs
  let a := ∑' n,m r n*m s n
  let b := ∑' n,(m r (2*n)+m r (2*n+1))*(m s (2*n)+m s (2*n+1))
  change a=2/5 at fine; change b=24/35 at coarse
  change (a+b/a-2)/(a+2-b/a)=r*s at prod
  change (b/a-1)*(1+(a+b/a-2)/(a+2-b/a))=r+s at sum
  rw [fine,coarse] at prod sum; norm_num at prod sum
  have z : (r-1/2)*(r-1/3)=0 := by nlinarith only [prod,congrArg (fun x : ℝ => r*x) sum]
  simpa only [mul_eq_zero,sub_eq_zero] using z
