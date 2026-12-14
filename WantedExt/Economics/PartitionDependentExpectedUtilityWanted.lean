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
preferences `≿_{π_t}` over the acts each description expresses that satisfies the Anscombe–Aumann
axioms and the sure-thing principle admits a partition-dependent expected utility representation,
and a family that admits one satisfies the Anscombe–Aumann axioms.

The source's Theorem 1 states an equivalence. Its necessity direction for the sure-thing principle
rests on its Lemma 2, whose proof takes the cells of `π(f̂, ĝ)` and `π(f̂', ĝ')` inside the event
where the two acts differ to coincide; on a filtration they need not, and the five-state family in
`DomainsTest/Economics/ExpectedUtility/PartitionDependent.lean` admits a representation but
violates the sure-thing principle. The two directions that hold are stated.

## References

* [D. S. Ahn and H. Ergin, *Framing contingencies* (§4.2, Theorem 1, p. 666, and Appendix A,
  Lemma 2, pp. 676–677)][ahn2010framing]
-/

@[expose] public section

open Set Convexity
open Domains.Economics.ExpectedUtility.PartitionDependent

namespace WantedExt.Economics.PartitionDependentExpectedUtilityWanted

/-- **Sufficiency of the axioms for partition-dependent expected utility on a filtration.** For a
filtration `{π_t}_{t=0}^T` of finite partitions of a state space `S`, with a finite set `X` of
prizes, a family of preferences `{≿_{π_t}}` that satisfies Axioms 1–6, the Anscombe–Aumann axioms
and the sure-thing principle, admits a partition-dependent expected utility representation.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§4.2, Theorem 1, p. 666)][ahn2010framing],
its "if" direction. The source's Theorem 1 states an equivalence. Its necessity direction for
Axiom 6 rests on Lemma 2 (Appendix A, pp. 676–677), whose proof takes the cells of `π(f̂, ĝ)` and
`π(f̂', ĝ')` inside the event where the two acts differ to coincide; on a filtration they need not,
and the five-state family in `DomainsTest/Economics/ExpectedUtility/PartitionDependent.lean` admits
a representation but violates Axiom 6. The two directions that hold are stated. -/
public theorem_wanted admitsPDEU_of_axioms {S X : Type*} [Fintype X]
    (π : ℕ → Finpartition (univ : Set S)) (T : ℕ∞)
    (R : ℕ → (S → StdSimplex ℝ X) → (S → StdSimplex ℝ X) → Prop)
    (hπ : IsDescriptionFiltration π T)
    (hR : SatisfiesAnscombeAumannAxioms R π T ∧ SatisfiesSureThingPrinciple R π T) :
    AdmitsPDEU R π T

/-- **Necessity of the Anscombe–Aumann axioms for partition-dependent expected utility on a
filtration.** For a filtration `{π_t}_{t=0}^T` of finite partitions of a state space `S`, with a
finite set `X` of prizes, a family of preferences `{≿_{π_t}}` that admits a partition-dependent
expected utility representation satisfies Axioms 1–5, the Anscombe–Aumann axioms.

Source: [D. S. Ahn and H. Ergin, *Framing contingencies* (§4.2, Theorem 1, p. 666)][ahn2010framing],
its "only if" direction for Axioms 1–5, with Lemma 1 (Appendix A, p. 676). The source's Theorem 1
states an equivalence. Its necessity direction for Axiom 6 rests on Lemma 2 (Appendix A,
pp. 676–677), whose proof takes the cells of `π(f̂, ĝ)` and `π(f̂', ĝ')` inside the event where the
two acts differ to coincide; on a filtration they need not, and the five-state family in
`DomainsTest/Economics/ExpectedUtility/PartitionDependent.lean` admits a representation but violates
Axiom 6. The two directions that hold are stated. -/
public theorem_wanted satisfiesAnscombeAumannAxioms_of_admitsPDEU {S X : Type*} [Fintype X]
    (π : ℕ → Finpartition (univ : Set S)) (T : ℕ∞)
    (R : ℕ → (S → StdSimplex ℝ X) → (S → StdSimplex ℝ X) → Prop)
    (hπ : IsDescriptionFiltration π T) (hR : AdmitsPDEU R π T) :
    SatisfiesAnscombeAumannAxioms R π T

end WantedExt.Economics.PartitionDependentExpectedUtilityWanted
