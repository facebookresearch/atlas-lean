/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.ThreeCnfPolynomial
public meta import MathlibExt.Complexity.ThreeCnfPolynomial

open ClausePolynomial MvPolynomial
private def f : List (List (Fin 2 × Bool)) := [[(0,true),(1,false)],[(1,true)]]
example : (formula f).totalDegree ≤ 6 := (specification f (by decide)).1
example : eval (fun _ : Fin 2 => (1:ℤ)) (formula f) = 1 := by
  simpa [f] using (specification f (by decide)).2.1 (fun _ => true)
example : (∑ x : Fin 2 → Bool, eval (fun i => (x i).toNat : Fin 2 → ℤ) (formula f)) = 1 := by
  rw [(specification f (by decide)).2.2]; decide
