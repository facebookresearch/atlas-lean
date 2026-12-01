/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Notation.Pi.Basic
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqSums
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Sums and differences for a constant function plus an identity coefficient on `C₄ × C₄`

## References

* Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for $C_4^2$*,
  INTEGERS 24 (2024), Article A30, pp. 1–21, Section 2, p. 3 (notation for $b,c,d$).
  https://math.colgate.edu/~integers/y30/y30.pdf#page=3
-/

namespace MetaMathlibExt

/-- **Sums and differences of an identity coefficient on a constant background.**
For integers $x,y$, let $a$ on $C_4^2$ have value $x+y$ at the identity and $y$ elsewhere.
Each sum $b_i$ is $4y$ with an extra $x$ at $i=0$. The alternating sums $c_i$ and
the differences $d_i$ are $x$ at $i=0$ and zero elsewhere. -/
public theorem c4Sq_sums_differences_single_add_const (x y : ℤ) :
    let a : Fin 4 × Fin 4 → ℤ := Pi.single 0 x + fun _ => y
    c4SqB a = Pi.single 0 x + (fun _ => 4 * y) ∧
      c4SqC a = Pi.single 0 x ∧ c4SqD a = Pi.single 0 x := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [c4SqB, Pi.single_apply] <;> ring
  · funext i
    fin_cases i <;> simp [c4SqC, Pi.single_apply]
  · funext i
    fin_cases i <;> simp [c4SqD, Pi.single_apply]

end MetaMathlibExt
