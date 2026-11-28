# Whether the best rational path-constrained flow fails to exceed the best integral one is NP-complete

Whether the best rational path-constrained flow fails to exceed the best integral one is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [Whether the best rational path-constrained flow fails to exceed the best integral one belongs to NP](path-constrained-flow-integrality-gap-me.md), and [SAT reduces to Whether the best rational path-constrained flow fails to exceed the best integral one](sat-dec-poly-many-one-red-path-constrain.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PATH CONSTRAINED NETWORK FLOW without an integrality gap as a decision problem](path-constrained-flow-integrality-gap-de.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Whether the best rational path-constrained flow fails to exceed the best integral one belongs to NP](path-constrained-flow-integrality-gap-me.md)
- [SAT reduces to Whether the best rational path-constrained flow fails to exceed the best integral one](sat-dec-poly-many-one-red-path-constrain.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [ND34], comment (Prömel, 1978).
