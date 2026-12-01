/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffPass

/-!
# The zero first pile in the Wythoff pass corner sets

The finite sets `A`, `B` and `C` have singleton restrictions to positions with first pile zero.

## References

* Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*,
  INTEGERS 25 (2025), Article G4, pp. 1–13, Definition 12 (p. 6) and Figures 3–5 (p. 7).
  https://math.colgate.edu/~integers/zg4/zg4.pdf
-/

namespace MetaMathlibExt

/-- **The zero first pile in the sets $A$, $B$ and $C$.** The only position with an empty first
pile in each of $A$ and $B$ is $(0,0)$, whereas the only such position in $C$ is $(0,1)$. -/
public theorem wythoffPass_sets_filter_fst_zero :
    (wythoffPassSetA.filter fun p => p.1 = 0) = {(0, 0)} ∧
    (wythoffPassSetB.filter fun p => p.1 = 0) = {(0, 0)} ∧
    (wythoffPassSetC.filter fun p => p.1 = 0) = {(0, 1)} := by
  decide

end MetaMathlibExt
