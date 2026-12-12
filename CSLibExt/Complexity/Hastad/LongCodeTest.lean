/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Pipeline

/-!
# Håstad's long-code test: completeness and soundness

On a projection game with a large enough left alphabet, Håstad's system of equations
`hastadSys p q G` has an assignment satisfying a `1 - δ` fraction of its equations when the game
is satisfiable, and no assignment satisfying more than a `1/2 + δ` fraction when the game has
small value. Every equation has three distinct variables, all below `numVars G`.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, Theorem 5.4 and Lemmas 5.1-5.3; S. Arora and B. Barak, *Computational Complexity: A
Modern Approach*, Cambridge University Press 2009, §22.5 (Theorem 22.16 and Lemma 22.17).
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

open MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF

/-- **Gap of Håstad's long-code test.** For every `δ > 0` there are a noise rate `p / q`, a value
bound `η > 0` and an alphabet size `M` such that for every well-formed projection game `G` with at
least one edge, a nonempty right alphabet and left alphabet of size at least `M`, the system
`S = hastadSys p q G` is nonempty, each of its equations has three distinct variables below
`numVars G`, some assignment satisfies at least `(1 - δ) |S|` of its equations if `G` is
satisfiable, and every assignment satisfies at most `(1/2 + δ) |S|` of them if `G` has value at
most `η`.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, Theorem 5.4. -/
theorem hastad_test_gap (δ : ℝ) (hδ : 0 < δ) :
    ∃ p q : ℕ, 0 < p ∧ p < q ∧ ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, ∀ G : IGame, G.WellFormed →
      0 < G.edges.length → 0 < G.LB → M ≤ G.LA →
      0 < (hastadSys p q G).length ∧
      (∀ c ∈ hastadSys p q G, c.x1 ≠ c.x2 ∧ c.x1 ≠ c.x3 ∧ c.x2 ≠ c.x3 ∧
        c.x1 < numVars G ∧ c.x2 < numVars G ∧ c.x3 < numVars G) ∧
      (G.Satisfiable → ∃ a : List Bool,
        (1 - δ) * ((hastadSys p q G).length : ℝ) ≤ xorSysSatCount (hastadSys p q G) a) ∧
      (G.ValueAtMost η → ∀ a : List Bool,
        (xorSysSatCount (hastadSys p q G) a : ℝ) ≤ (1 / 2 + δ) * (hastadSys p q G).length) := by
  sorry

end Cslib.Complexity.Hastad
