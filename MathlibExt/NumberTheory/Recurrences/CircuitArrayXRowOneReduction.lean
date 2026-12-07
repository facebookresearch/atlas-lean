/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.CircuitArray

/-!
# Right-edge reduction for row one of the one-variable circuit array

For column `k + 2`, with `k` a natural number, the row-one entry in `ℚ(X)` is the right edge
obtained from three triangles of the grid after `k + 1` reductions.

## References

- Emily J. Evans and Russell Jay Hendel, *Recursions and Characteristic Polynomials of the Rows
  of the Circuit Array*, Fibonacci Quarterly 62 (2024), no. 4, 290–304, Section 2, Steps 2–5 and
  Definition 2.4. The right-edge rule follows the reduction steps and Figure 2 rather than the
  misprinted display (2.4), as in `MetaMathlibExt.circuitRightEdge`.
-/

namespace MetaMathlibExt

/-- **Grid reduction for a row-one entry.** For every natural number $k$, the entry in row one
and column $k+2$ of the one-variable circuit array is the right-edge reduction of triangles
$t$, $u$, $v$ in the grid after $k+1$ reductions. Their (grid row, diagonal) indices are
$(2k+3,k+1)$, $(2k+3,k+2)$ and $(2k+4,k+2)$, respectively. The result is $Y$ applied to the
bottom-left arm of $u$, the bottom-right arm of $t$ and the top arm of $v$, in that order. -/
public theorem circuitArrayX_row_one_reduce (k : ℕ) :
    let bdry (m : ℕ) : Option (RatFunc ℚ) :=
      if m = 1 then some ((RatFunc.X - 3) / RatFunc.X) else none
    let t := circuitGrid bdry (k + 1) (2 * k + 3) (k + 1)
    let u := circuitGrid bdry (k + 1) (2 * k + 3) (k + 2)
    let v := circuitGrid bdry (k + 1) (2 * k + 4) (k + 2)
    circuitArrayX 1 (k + 2) =
      circuitY (circuitDelta (u .base) (u .left) (u .right))
        (circuitDelta (t .right) (t .base) (t .left))
        (circuitDelta (v .left) (v .right) (v .base)) := by
  dsimp only
  rw [circuitArrayX, circuitArrayOf, show 2 * (k + 2) - 1 = 2 * k + 3 by omega,
    show k + 2 - (1 + 1) / 2 = k + 1 by omega, ite_eq_right (by decide),
    circuitGrid_succ_right _ (k + 1) (2 * k + 3) (k + 1) (by omega)]
  rfl

end MetaMathlibExt
