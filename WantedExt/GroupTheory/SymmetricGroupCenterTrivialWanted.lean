/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.Subgroup.Center

namespace WantedExt.GroupTheory.SymmetricGroupCenterTrivialWanted

/-- **The center of the symmetric group of degree at least three is trivial.** For every
natural number $n \ge 3$, the center of the symmetric group $S_n$ of $\{0, \dots, n - 1\}$
is the trivial subgroup: the identity is the only permutation that commutes with every
permutation.

Sources: Keith Conrad, *Subgroup series I*, §4, Remark 4.30, pp. 12–13;
Thomas W. Judson, *Abstract Algebra: Theory and Applications* (2026), §5.4, Exercise 33, p. 75.
-/
public theorem_wanted symmetricGroup_center_eq_bot (n : ℕ) (hn : 3 ≤ n) :
    Subgroup.center (Equiv.Perm (Fin n)) = ⊥

end WantedExt.GroupTheory.SymmetricGroupCenterTrivialWanted
