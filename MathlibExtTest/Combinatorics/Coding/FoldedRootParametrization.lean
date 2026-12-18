/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.FoldedRootParametrization
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open MathlibExt.Coding.FoldedRootParametrization Polynomial Finset
namespace MathlibExtTest.Coding.FoldedRootParametrization
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **A later row removes the apparent freedom.** Over the five-element field with $γ=-1$,
use constant messages and multipliers $1+X,-1$. Row zero has a zero pivot, but the full
left side is $Xf$. Target $X$ therefore forces $f=1$, while target one has no solution.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.3.2, Claim 17.3.5 and Corollary 17.3.6, pp. 358–361.
The book gives affine containment; this example checks strict containment and inconsistency. -/
public theorem late_constraint :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let A : Fin 2 → (ZMod 5)[X] := ![1+X, -1]
    slots (-1) A 1 = univ ∧ solutions (-1) A X 1 = {fun _ ↦ 1} ∧
      solve (ZMod.finEquiv 5).symm.toEquiv (-1) A 1 1 = none := by
  intro _ A
  have hl (c : Fin 1 → ZMod 5) : (∑ i, A i * (polynomial c).comp
      (C ((-1 : ZMod 5) ^ i.val) * X)) = X * C (c 0) := by
    simp [A, polynomial_sum, Fin.sum_univ_two]; ring
  refine ⟨?_, ?_, ?_⟩
  · ext j; fin_cases j; simp [slots, entry, A, Fin.sum_univ_two]
  · ext c; rw [solutions_spec, hl, mem_singleton]
    constructor
    · intro he; funext j; fin_cases j
      simpa [mul_comm X] using congrArg (fun p : (ZMod 5)[X] ↦ p.coeff 1) he
    · rintro rfl; simp
  · rw [solve_none]; rintro ⟨c, hc⟩; rw [hl] at hc
    simpa [mul_comm X] using congrArg (fun p : (ZMod 5)[X] ↦ p.coeff 0) hc

end MathlibExtTest.Coding.FoldedRootParametrization
