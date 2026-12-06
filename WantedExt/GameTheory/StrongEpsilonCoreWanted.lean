/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Nucleolus

@[expose] public section

namespace MathlibExt.GameTheory.StrongEpsilonCoreWanted

open ShapleyValue Nucleolus
open scoped BigOperators

/-- **Strong ε-core.** For a normalized transferable-utility game on a finite player set and
a real number `ε`, the strong `ε`-core is the set of efficient payoff vectors (preimputations)
at which the excess of each proper nonempty coalition is at most `ε`. There is no separate
individual-rationality condition. The slack is uniform and additive, without a coalition-size
factor, and `ε` may be any real number, including a negative one. Normalization is encoded
by `CoopGame.empty`.

Sources: Benedek, Fliege and Nguyen, *Finding and verifying the nucleolus of cooperative
games*, §§1 and 2.1,
[DOI:10.1007/s10107-020-01527-9](https://doi.org/10.1007/s10107-020-01527-9);
Li and Conitzer, *Cooperative Game Solution Concepts That Maximize Stability under Noise*,
Definition 1, [DOI:10.1609/aaai.v29i1.9300](https://doi.org/10.1609/aaai.v29i1.9300);
Bejan and Gómez, *Core extensions for non-balanced TU-games*, §2,
[DOI:10.1007/s00182-008-0135-4](https://doi.org/10.1007/s00182-008-0135-4). -/
def strongEpsilonCore {Player : Type*} [Fintype Player] [DecidableEq Player]
    (v : CoopGame Player) (ε : ℝ) : Set (Player → ℝ) :=
  {x | x ∈ preimputations v ∧ ∀ S ∈ properCoalitions, excess v x S ≤ ε}

end MathlibExt.GameTheory.StrongEpsilonCoreWanted
