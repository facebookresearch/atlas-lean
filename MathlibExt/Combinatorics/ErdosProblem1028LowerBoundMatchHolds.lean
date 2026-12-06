/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ErdosProblem1028ThetaGrowthHolds

/-!
# The matching lower bound for Erdős Problem 1028

This module defines `lowerBoundMatch` and proves `lowerBoundMatch_holds`: it is the lower half of
the growth `H(n) = Θ(n ^ (3 / 2))` proved as `thetaGrowth_holds`.

Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace MathlibExt.Combinatorics.ErdosProblem1028Wanted

/-- The matching lower bound `n ^ (3 / 2) =O H` (established). -/
def lowerBoundMatch : Prop :=
  (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) =O[atTop]
    (fun n => (H n : ℝ))

/--
Resolved true: All four targets are established bounds on H(n), the minimum over +-1 colourings of
the pairs of {1..n} of the maximum subset imbalance. Erdos [Er63d, Theorem II, p. 31] proved H(n) <
C n^{3/2}; his printed lower bound n/4 <= H(n) fails for n = 1 and n = 5 and holds for large n.
Erdos-Spencer [ErSp71, Theorem (5) with k = 2, p. 380] proved c n^{3/2} <= H(n) for large n. Lean
sums f(x,y) over x<y, the standard unordered-pair reading; with ordered pairs and asymmetric f the
source formula would make H trivially 0, so the unordered reading is the intended one. A Lean proof
of the upstream statement is also linked from formal-conjectures. This records external mathematics;
no external Lean proof was replayed or imported by this migration. This target holds: n^{3/2} =O(H):
Erdos-Spencer [ErSp71]. Source: Erdos Problems #1028 (T. F. Bloom), accessed 2026-11-26,
https://www.erdosproblems.com/1028; formal-conjectures ErdosProblems/1028.lean, research solved,
formal_proof link to plby/lean-proofs src/v4.29.1/ErdosProblems/Erdos1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1028`.
-/
public theorem lowerBoundMatch_holds : lowerBoundMatch :=
  thetaGrowth_holds.isBigO_symm

end MathlibExt.Combinatorics.ErdosProblem1028Wanted
