# REGULAR GRAMMAR INEQUIVALENCE for grammars generating finite languages is NP-complete

The decision problem [REGULAR GRAMMAR INEQUIVALENCE for grammars generating finite languages](regular-grammar-inequivalence-finite-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [REGULAR GRAMMAR INEQUIVALENCE for grammars generating finite languages belongs to NP](regular-grammar-inequivalence-finite-mem.md), and [SAT reduces to REGULAR GRAMMAR INEQUIVALENCE for grammars generating finite languages](sat-dec-poly-many-one-red-regular-gramma.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Regular Grammar Inequivalence Finite Dec](regular-grammar-inequivalence-finite-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [REGULAR GRAMMAR INEQUIVALENCE for grammars generating finite languages belongs to NP](regular-grammar-inequivalence-finite-mem.md)
- [SAT reduces to REGULAR GRAMMAR INEQUIVALENCE for grammars generating finite languages](sat-dec-poly-many-one-red-regular-gramma.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL14], comment.
