# LONGEST DIRECTED CIRCUIT is NP-complete

The decision problem LONGEST DIRECTED CIRCUIT is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Garey and Johnson (1979), [ND28], comment; Karp (1972), DIRECTED HAMILTONIAN CIRCUIT.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [LONGEST DIRECTED CIRCUIT belongs to NP](longest-directed-circuit-mem-np.md), and [SAT reduces to LONGEST DIRECTED CIRCUIT](sat-dec-poly-many-one-red-longest-direct.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem LONGEST DIRECTED CIRCUIT](longest-directed-circuit-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [LONGEST DIRECTED CIRCUIT belongs to NP](longest-directed-circuit-mem-np.md)
- [SAT reduces to LONGEST DIRECTED CIRCUIT](sat-dec-poly-many-one-red-longest-direct.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
