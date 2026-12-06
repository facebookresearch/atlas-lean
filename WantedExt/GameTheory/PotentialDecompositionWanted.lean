/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.PotentialGame

public section

namespace MathlibExt.GameTheory.PotentialDecompositionWanted

open MathlibExt.GameTheory.PotentialGame

/-- Real costs admit an exact potential if and only if they are the sum of a
coordination game, with one common profile cost `P`, and a dummy game, whose cost
`d i` is independent of player `i`'s own strategy. No finiteness or nonemptiness
assumptions are required.

Source: Dov Monderer and Lloyd S. Shapley, *Potential Games*, Games and Economic
Behavior 14 (1996), 124–143, §2, equation (2.2) with all weights equal to one. -/
theorem_wanted exists_exactPotential_iff_coordination_add_dummy
    {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (cost : ι → (∀ j, S j) → ℝ) :
    (∃ Φ, IsExactPotential cost Φ) ↔
      ∃ (P : (∀ j, S j) → ℝ) (d : ι → (∀ j, S j) → ℝ),
        (∀ i s, cost i s = P s + d i s) ∧
          (∀ s i (a : S i), d i (Function.update s i a) = d i s)

end MathlibExt.GameTheory.PotentialDecompositionWanted
