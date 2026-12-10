/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.WordMetricQuasiIsometry
public import MathlibExt.GroupTheory.WordMetricComparison

namespace MathlibExt.GroupTheory.QuasiIsometricFinitelyGeneratedGroupsWanted

/-- **Quasi-isometry is independent of finite generating sets.** A finitely generated group
`G` is quasi-isometric to a metric space `X` for some finite generating family if and only if
it is so for every finite generating family. Likewise, finitely generated groups `G` and `H`
are quasi-isometric for some pair of finite generating families if and only if they are so
for every pair. The identity between two finite word metrics is bi-Lipschitz, as expressed by
`Group.Generators.exists_wordLength_bilipschitz`.

The word metric supplied by `P.normedGroup` has distance `P.wordLength (g⁻¹ * h)`, the minimum
length of a signed word representing `g⁻¹ * h`, equivalently the undirected Cayley graph path
metric. Families indexed by `Fin n` enumerate finite generating sets; repetitions and the
empty family for the trivial group are allowed. The metric on `X` is kept fixed.

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg lecture notes,
29 July 2022, Definitions 4.2.3 and 4.2.7 and Proposition 4.2.5 (pp. 93–94),
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public theorem_wanted quasiIsometry_independent_of_finite_generators
    (G H X : Type*) [Group G] [Group H] [Group.FG G] [Group.FG H] [MetricSpace X] :
    (WordMetricQuasiIsometricTo G X ↔
      ∀ (n : ℕ) (P : Group.Generators G (Fin n)),
        @Metric.QuasiIsometric G X P.normedGroup.toPseudoMetricSpace _) ∧
    ((∃ (n m : ℕ) (P : Group.Generators G (Fin n)) (Q : Group.Generators H (Fin m)),
        @Metric.QuasiIsometric G H P.normedGroup.toPseudoMetricSpace
          Q.normedGroup.toPseudoMetricSpace) ↔
      ∀ (n m : ℕ) (P : Group.Generators G (Fin n)) (Q : Group.Generators H (Fin m)),
        @Metric.QuasiIsometric G H P.normedGroup.toPseudoMetricSpace
          Q.normedGroup.toPseudoMetricSpace)

end MathlibExt.GroupTheory.QuasiIsometricFinitelyGeneratedGroupsWanted
