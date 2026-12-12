/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueries
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Defs

/-!
# Tuple-independent probabilistic databases

A fact `(r, t)` is the tuple `t` of the relation named `r`, and a finite set of facts is the
database (`ConjunctiveQueries.DB`) that gives each relation name its tuples (`database`). A
tuple-independent probabilistic database (`TupleIndependentDB`) is a finite set of facts with a
rational probability in `[0, 1]` for each of them. Its possible worlds are the subsets of its
facts, each fact present independently: a world `B` has probability
`p(B) = ∏_{t ∈ B} p(t) · ∏_{t ∉ B} (1 - p(t))` (`TupleIndependentDB.worldProb`), and these
probabilities are nonnegative and sum to `1` (`worldProb_nonneg`, `sum_worldProb`). The
probability of a Boolean query, a property of databases, is the total probability of the worlds
whose database has the property (`TupleIndependentDB.queryProb`); it lies in `[0, 1]`.

## References

* N. Dalvi and D. Suciu, *The dichotomy of conjunctive queries on probabilistic structures*,
  Proceedings of the 26th ACM Symposium on Principles of Database Systems (PODS), 2007, pp. 293–302,
  Section 1, equations (1) and (2); read in arXiv:cs/0612102v2 (13 January 2007); Section 1 and
  equations (1)–(2) as numbered there. -/

@[expose] public section

namespace Cslib.Databases.TupleIndependent

open Cslib.Databases.ConjunctiveQueries

/-- **The database of a set of facts.** A fact `(r, t)` is the tuple `t` of the relation named
`r`. The database of a finite set `B` of facts gives each relation name `r` the finite set of
tuples `t` with `(r, t) ∈ B`.

Source: N. Dalvi and D. Suciu, *The dichotomy of conjunctive queries on probabilistic structures*,
PODS 2007, Section 1, where a substructure `B` of `A` keeps a subset `R_i^B ⊆ R_i^A` of the tuples
of each relation; read in arXiv:cs/0612102v2 (13 January 2007); Section 1 and equations (1)–(2) as
numbered there. -/
def database (B : Finset (ℕ × List ℕ)) : DB :=
  fun r => (B.filter fun f => f.1 = r).image Prod.snd

/-- **Tuple-independent probabilistic database.** A finite set `facts` of facts `(r, t)`, the
tuple `t` of the relation named `r`, together with a map `prob` that gives each fact `t` of
`facts` a rational probability `prob t ∈ [0, 1]`. The values of `prob` outside `facts` play no
role. The domain of the structure is left implicit: the possible worlds keep it and choose only
which facts to keep, and the conjunctive queries of `ConjunctiveQueries` read only the facts.

Source: N. Dalvi and D. Suciu, *The dichotomy of conjunctive queries on probabilistic structures*,
PODS 2007, Section 1, the tuple-independent probabilistic structure `(A, p)`; read in
arXiv:cs/0612102v2 (13 January 2007); Section 1 and equations (1)–(2) as numbered there. -/
structure TupleIndependentDB where
  /-- The facts of the database. -/
  facts : Finset (ℕ × List ℕ)
  /-- The probability of each fact. -/
  prob : ℕ × List ℕ → ℚ
  /-- Every fact has a nonnegative probability. -/
  prob_nonneg : ∀ t ∈ facts, 0 ≤ prob t
  /-- Every fact has a probability at most `1`. -/
  prob_le_one : ∀ t ∈ facts, prob t ≤ 1

namespace TupleIndependentDB

variable (D : TupleIndependentDB)

/-- **Probability of a possible world.** For a tuple-independent probabilistic database
`(A, p)` and a set `B` of facts, `p(B) = ∏_{t ∈ B} p(t) · ∏_{t ∈ A \ B} (1 - p(t))`. The
possible worlds of `(A, p)` are the subsets `B ⊆ A`, each fact of `A` being present
independently with its probability; on them these values form a probability distribution
(`worldProb_nonneg`, `sum_worldProb`).

Source: N. Dalvi and D. Suciu, *The dichotomy of conjunctive queries on probabilistic structures*,
PODS 2007, Section 1, equation (1); read in arXiv:cs/0612102v2 (13 January 2007); Section 1 and
equations (1)–(2) as numbered there. -/
def worldProb (B : Finset (ℕ × List ℕ)) : ℚ :=
  (∏ t ∈ B, D.prob t) * ∏ t ∈ D.facts \ B, (1 - D.prob t)

open Classical in
/-- **Probability of a Boolean query.** For a tuple-independent probabilistic database
`(A, p)` and a Boolean query `q`, given as a property of databases,
`p(q) = ∑_{B ⊆ A, B ⊨ q} p(B)`: the sum of `p(B) = ∏_{t ∈ B} p(t) · ∏_{t ∈ A \ B} (1 - p(t))`
over the sets `B ⊆ A` of facts whose database (`database B`) has the property `q`. For a
Boolean conjunctive query `Q`, `q E` is the existence of an assignment that satisfies the body of
`Q` in `E` (`ConjunctiveQueries.Satisfies`). The source defines (2) for conjunctive properties;
any property of the facts is allowed here.

Source: N. Dalvi and D. Suciu, *The dichotomy of conjunctive queries on probabilistic structures*,
PODS 2007, Section 1, equations (1) and (2); read in arXiv:cs/0612102v2 (13 January 2007); Section 1
and equations (1)–(2) as numbered there. -/
noncomputable def queryProb (q : DB → Prop) : ℚ :=
  ∑ B ∈ D.facts.powerset.filter (fun B => q (database B)), D.worldProb B

/-- **World probabilities are nonnegative.** For a tuple-independent probabilistic database
`(A, p)` and a world `B ⊆ A`, `0 ≤ p(B)`.

Source: N. Dalvi and D. Suciu, *The dichotomy of conjunctive queries on probabilistic structures*,
PODS 2007, Section 1, equation (1); read in arXiv:cs/0612102v2 (13 January 2007); Section 1 and
equations (1)–(2) as numbered there. -/
theorem worldProb_nonneg {B : Finset (ℕ × List ℕ)} (hB : B ⊆ D.facts) : 0 ≤ D.worldProb B :=
  mul_nonneg (Finset.prod_nonneg fun t ht => D.prob_nonneg t (hB ht))
    (Finset.prod_nonneg fun t ht => sub_nonneg.mpr (D.prob_le_one t (Finset.mem_sdiff.mp ht).1))

/-- **World probabilities sum to one.** For a tuple-independent probabilistic database
`(A, p)`, `∑_{B ⊆ A} p(B) = 1`.

Source: N. Dalvi and D. Suciu, *The dichotomy of conjunctive queries on probabilistic structures*,
PODS 2007, Section 1, equation (1); read in arXiv:cs/0612102v2 (13 January 2007); Section 1 and
equations (1)–(2) as numbered there. -/
theorem sum_worldProb : ∑ B ∈ D.facts.powerset, D.worldProb B = 1 := by
  unfold worldProb
  rw [← Finset.prod_add (fun t => D.prob t) (fun t => 1 - D.prob t) D.facts]
  simp

/-- **Query probabilities lie in `[0, 1]`.** For a tuple-independent probabilistic database
`(A, p)` and a Boolean query `q`, `0 ≤ p(q) ≤ 1`.

Derived here from equations (1) and (2) of N. Dalvi and D. Suciu, *The dichotomy of conjunctive
queries on probabilistic structures*, PODS 2007, Section 1; read in arXiv:cs/0612102v2 (13 January
2007); Section 1 and equations (1)–(2) as numbered there. -/
theorem queryProb_mem_Icc (q : DB → Prop) : D.queryProb q ∈ Set.Icc (0 : ℚ) 1 := by
  classical
  unfold queryProb
  constructor
  · exact Finset.sum_nonneg fun B hB =>
      D.worldProb_nonneg (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)
  · rw [← D.sum_worldProb]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun B hB _ =>
      D.worldProb_nonneg (Finset.mem_powerset.mp hB)

end TupleIndependentDB

end Cslib.Databases.TupleIndependent
