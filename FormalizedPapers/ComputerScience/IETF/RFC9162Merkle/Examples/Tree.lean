/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9162Merkle.Levels

/-!
# Examples: RFC 9162 §2.1.5 and the verification algorithms

Hashes are free terms (`T`): two hashes are equal exactly when they are the same tree, an
idealized collision-free hash. The `#guard` checks are evaluated when the module builds; they
are not kernel-checked.
-/

namespace Rfc9162Merkle.Examples

open Rfc9162Merkle.Spec Rfc9162Merkle.Levels

/-- Free hash terms: a leaf hash, an interior node, the empty-tree hash. -/
inductive T where
  | lf (n : Nat)
  | nd (l r : T)
  | em
  deriving DecidableEq, Repr

/-- The leaf hashes `d0, ..., d(n-1)`. -/
def leaves (n : Nat) : List T := (List.range n).map T.lf
/-- MTH of the first `n` leaves. -/
def root (n : Nat) : T := mth T.nd T.em (leaves n)
/-- PATH(m, D_n). -/
def P (m n : Nat) : List T := path T.nd T.em m (leaves n)
/-- PROOF(m, D_n). -/
def C (m n : Nat) : List T := proof T.nd T.em m (leaves n)

/- §2.1.5: the inclusion proof for d0 in the 7-leaf tree is `[b, h, l]`; for d3 `[c, g, l]`,
for d4 `[f, j, k]`, for d6 `[i, k]`. -/
#guard P 0 7 = [T.lf 1, T.nd (T.lf 2) (T.lf 3), T.nd (T.nd (T.lf 4) (T.lf 5)) (T.lf 6)]
#guard P 3 7 = [T.lf 2, T.nd (T.lf 0) (T.lf 1), T.nd (T.nd (T.lf 4) (T.lf 5)) (T.lf 6)]
#guard P 4 7 = [T.lf 5, T.lf 6, T.nd (T.nd (T.lf 0) (T.lf 1)) (T.nd (T.lf 2) (T.lf 3))]
#guard P 6 7 = [T.nd (T.lf 4) (T.lf 5), T.nd (T.nd (T.lf 0) (T.lf 1)) (T.nd (T.lf 2) (T.lf 3))]

/- §2.1.5 consistency proofs: PROOF(3, D[7]) = [c, d, g, l], PROOF(4, D[7]) = [l],
PROOF(6, D[7]) = [i, j, k]. -/
#guard C 3 7 = [T.lf 2, T.lf 3, T.nd (T.lf 0) (T.lf 1), T.nd (T.nd (T.lf 4) (T.lf 5)) (T.lf 6)]
#guard C 4 7 = [T.nd (T.nd (T.lf 4) (T.lf 5)) (T.lf 6)]
#guard C 6 7 = [T.nd (T.lf 4) (T.lf 5), T.lf 6,
  T.nd (T.nd (T.lf 0) (T.lf 1)) (T.nd (T.lf 2) (T.lf 3))]

/- §2.1.3.2 accepts every genuine inclusion proof for trees of up to 32 leaves, and rejects
every other leaf with that proof for trees of up to 20 leaves. -/
#guard (List.range 33).all fun n => (List.range n).all fun m =>
  verifyInclusion T.nd m n (T.lf m) (P m n) (root n)
#guard (List.range 21).all fun n => (List.range n).all fun m => (List.range n).all fun j =>
  j == m || !verifyInclusion T.nd m n (T.lf j) (P m n) (root n)

/- §2.1.4.2 accepts every genuine consistency proof for `0 < m < n ≤ 32`, and rejects it
against the wrong first or second root. -/
#guard (List.range 33).all fun n => (List.range n).all fun m =>
  m == 0 || (verifyConsistency T.nd m n (root m) (root n) (C m n) &&
    !verifyConsistency T.nd m n (root (m + 1)) (root n) (C m n) &&
    !verifyConsistency T.nd m n (root m) (root (n + 1)) (C m n))

/- The bottom-up reading agrees with MTH and PATH (`upN_eq_mth`, `levelPath_eq_path`). -/
#guard (List.range 33).all fun n => n == 0 ||
  (upN T.nd 6 (leaves n) == [root n] &&
    (List.range n).all fun m => levelPath T.nd 6 m (leaves n) == P m n)

end Rfc9162Merkle.Examples
