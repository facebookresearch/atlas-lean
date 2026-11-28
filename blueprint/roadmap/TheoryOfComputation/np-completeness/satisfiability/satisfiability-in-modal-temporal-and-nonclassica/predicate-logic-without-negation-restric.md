# PREDICATE LOGIC WITHOUT NEGATION restricted to existential sentences over two constants is NP-complete

The decision problem [PREDICATE LOGIC WITHOUT NEGATION restricted to existential sentences over two constants](predicate-logic-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PREDICATE LOGIC WITHOUT NEGATION restricted to existential sentences over two constants belongs to NP](predicate-logic-mem-np.md), and [SAT reduces to PREDICATE LOGIC WITHOUT NEGATION restricted to existential sentences over two constants](sat-dec-poly-many-one-red-predicate-logi.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Predicate Logic Dec](predicate-logic-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PREDICATE LOGIC WITHOUT NEGATION restricted to existential sentences over two constants belongs to NP](predicate-logic-mem-np.md)
- [SAT reduces to PREDICATE LOGIC WITHOUT NEGATION restricted to existential sentences over two constants](sat-dec-poly-many-one-red-predicate-logi.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [LO15], comment; Kozen (1977).
