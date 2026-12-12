/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffPass

/-!
# Membership in the Wythoff pass corner sets

These characterizations express membership in the sets `A`, `B` and `C` as disjunctions of
coordinate-pair equalities, for arbitrary natural pile sizes. They allow callers to reason
about membership without unfolding the finite sets.

## References

* Ryohei Miyadera, Hikaru Manabe, and Masanori Fukui, *Wythoff's Game with a Pass*,
  INTEGERS 25 (2025), Article G4, pp. 1–13, Definition 12 (p. 6) and Figures 3–5 (p. 7).
  https://math.colgate.edu/~integers/zg4/zg4.pdf
-/

namespace MetaMathlibExt

/-- **Membership in $A$.** A pair of natural pile sizes belongs to $A$ exactly when it is
one of $(0,0)$, $(1,2)$, $(2,1)$, $(3,5)$, $(4,7)$, $(5,3)$, or $(7,4)$. -/
public theorem mem_wythoffPassSetA_iff (x y : ℕ) : (x, y) ∈ wythoffPassSetA ↔
    (x, y) = (0, 0) ∨ (x, y) = (1, 2) ∨ (x, y) = (2, 1) ∨ (x, y) = (3, 5) ∨
    (x, y) = (4, 7) ∨ (x, y) = (5, 3) ∨ (x, y) = (7, 4) := by
  simp only [wythoffPassSetA, Finset.mem_insert, Finset.mem_singleton]

/-- **Membership in $B$.** A pair of natural pile sizes belongs to $B$ exactly when it is
one of $(0,0)$, $(1,3)$, $(3,1)$, $(2,5)$, $(5,2)$, $(4,8)$, $(8,4)$, $(6,7)$, or $(7,6)$. -/
public theorem mem_wythoffPassSetB_iff (x y : ℕ) : (x, y) ∈ wythoffPassSetB ↔
    (x, y) = (0, 0) ∨ (x, y) = (1, 3) ∨ (x, y) = (3, 1) ∨ (x, y) = (2, 5) ∨
    (x, y) = (5, 2) ∨ (x, y) = (4, 8) ∨ (x, y) = (8, 4) ∨ (x, y) = (6, 7) ∨
    (x, y) = (7, 6) := by
  simp only [wythoffPassSetB, Finset.mem_insert, Finset.mem_singleton]

/-- **Membership in $C$.** A pair of natural pile sizes belongs to $C$ exactly when it is
one of $(0,1)$, $(1,0)$, $(2,2)$, $(3,6)$, $(6,3)$, $(4,8)$, $(8,4)$, $(5,7)$, or $(7,5)$. -/
public theorem mem_wythoffPassSetC_iff (x y : ℕ) : (x, y) ∈ wythoffPassSetC ↔
    (x, y) = (0, 1) ∨ (x, y) = (1, 0) ∨ (x, y) = (2, 2) ∨ (x, y) = (3, 6) ∨
    (x, y) = (6, 3) ∨ (x, y) = (4, 8) ∨ (x, y) = (8, 4) ∨ (x, y) = (5, 7) ∨
    (x, y) = (7, 5) := by
  simp only [wythoffPassSetC, Finset.mem_insert, Finset.mem_singleton]

end MetaMathlibExt
