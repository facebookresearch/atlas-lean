/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin
public import MathlibExt.GameTheory.Nucleolus

/-! # Least core of a transferable-utility game -/

@[expose] public section

namespace MathlibExt.GameTheory.LeastCoreWanted

open ShapleyValue Nucleolus

/-- The largest excess among proper nonempty coalitions. The cardinality bound ensures
that the maximum is over a nonempty family. -/
noncomputable def largestExcess {Player : Type*} [Fintype Player] [DecidableEq Player]
    (v : CoopGame Player) (hcard : 2 ≤ Fintype.card Player) (x : Player → ℝ) : ℝ :=
  (properCoalitions (Player := Player)).sup' (by
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (Nat.lt_of_succ_le hcard)
    refine ⟨{i}, (mem_properCoalitions {i}).mpr ⟨Finset.singleton_nonempty i, ?_⟩⟩
    intro h
    have hj : j ∈ ({i} : Finset Player) := h.symm ▸ Finset.mem_univ j
    exact hij (Finset.mem_singleton.mp hj).symm) (excess v x)

/-- **Least core of a transferable-utility game.** On a finite player type with at least
two players, the least core consists exactly of the efficient payoff vectors minimizing
the largest proper nonempty coalition excess over all efficient payoff vectors.
Efficiency means that the total payoff equals the worth of the grand coalition, and
coalition excess is worth minus the sum of its members' payoffs. Individual rationality
is not required. Neither the empty nor grand coalition enters the maximum, and the
maximum may be negative.

Sources: Benedek, Fliege and Nguyen, *Finding and verifying the nucleolus of cooperative
games*, §§1 and 2.1, pp. 136, 138, https://doi.org/10.1007/s10107-020-01527-9;
Li and Conitzer, *Cooperative Game Solution Concepts That Maximize Stability under Noise*,
Definition 1, pp. 979–980, https://doi.org/10.1609/aaai.v29i1.9300. -/
def_wanted leastCore {Player : Type*} [Fintype Player] [DecidableEq Player]
    (v : CoopGame Player) (hcard : 2 ≤ Fintype.card Player) :
    {C : Set (Player → ℝ) // ∀ x : Player → ℝ,
      x ∈ C ↔ x ∈ preimputations v ∧
        ∀ y : Player → ℝ, y ∈ preimputations v →
          largestExcess v hcard x ≤ largestExcess v hcard y}

end MathlibExt.GameTheory.LeastCoreWanted
