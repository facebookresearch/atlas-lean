# SATISFIABILITY OF BOOLEAN EXPRESSIONS over any fixed set of binary connectives that expresses `x ∧ ¬y` is NP-complete

For every `B : List ℕ` with `ExpressesAndNot B`, the decision problem [SATISFIABILITY OF BOOLEAN EXPRESSIONS over any fixed set of binary connectives that expresses `x ∧ ¬y`](satisfiability-of-boolean-expressions-ha.md) at `B` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SATISFIABILITY OF BOOLEAN EXPRESSIONS over any fixed set of binary connectives that expresses `x ∧ ¬y` belongs to NP](satisfiability-of-boolean-expressions-ha-2.md), and [SAT reduces to SATISFIABILITY OF BOOLEAN EXPRESSIONS over any fixed set of binary connectives that expresses `x ∧ ¬y`](sat-dec-poly-many-one-red-satisfiability.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Satisfiability Of Boolean Expressions Hard Bases Dec](satisfiability-of-boolean-expressions-ha.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SATISFIABILITY OF BOOLEAN EXPRESSIONS over any fixed set of binary connectives that expresses `x ∧ ¬y` belongs to NP](satisfiability-of-boolean-expressions-ha-2.md)
- [SAT reduces to SATISFIABILITY OF BOOLEAN EXPRESSIONS over any fixed set of binary connectives that expresses `x ∧ ¬y`](sat-dec-poly-many-one-red-satisfiability.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [LO7], comment; Lewis (1979).
