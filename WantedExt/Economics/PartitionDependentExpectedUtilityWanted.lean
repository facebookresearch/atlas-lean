/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ExpectedUtility.PartitionDependent

/-!
# Partition-dependent expected utility on a filtration: the characterization

For a filtration of descriptions `π_0 = {S} < π_1 < ⋯` of a state space, a family of
preferences `≿_{π_t}` over the acts each description expresses admits a partition-dependent
expected utility representation exactly when it satisfies the Anscombe–Aumann axioms and the
sure-thing principle.

## References

* [D. S. Ahn and H. Ergin, *Framing contingencies* (§4.2, Theorem 1, p. 666)][ahn2010framing]
-/

@[expose] public section

open Set Convexity
open Domains.Economics.ExpectedUtility.PartitionDependent

namespace WantedExt.Economics.PartitionDependentExpectedUtilityWanted

/-- **Characterization of partition-dependent expected utility on a filtration.** For a filtration
`{π_t}_{t=0}^T` of finite partitions of a state space `S`, with a finite set `X` of prizes, a
family of preferences `{≿_{π_t}}` admits a partition-dependent expected utility representation if
and only if it satisfies Axioms 1–6: the Anscombe–Aumann axioms and the sure-thing principle.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§4.2, Theorem 1,
p. 666)][ahn2010framing]. -/
public theorem_wanted admitsPDEU_iff_axioms {S X : Type*} [Fintype X]
    (π : ℕ → Finpartition (univ : Set S)) (T : ℕ∞)
    (R : ℕ → (S → StdSimplex ℝ X) → (S → StdSimplex ℝ X) → Prop)
    (hπ : IsDescriptionFiltration π T) :
    AdmitsPDEU R π T ↔
      SatisfiesAnscombeAumannAxioms R π T ∧ SatisfiesSureThingPrinciple R π T

end WantedExt.Economics.PartitionDependentExpectedUtilityWanted
