# PATH WITH FORBIDDEN PAIRS OF ARCS is NP-complete

PATH WITH FORBIDDEN PAIRS OF ARCS is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Garey and Johnson (1979), [GT54], comment; Gabow, Maheshwari and Osterweil (1976).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATH WITH FORBIDDEN PAIRS OF ARCS belongs to NP](../part-04/path-with-forbidden-pairs-of-arcs-mem-np.md), and [SAT reduces to PATH WITH FORBIDDEN PAIRS OF ARCS](../part-04/sat-dec-poly-many-one-red-path-with-forb-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PATH WITH FORBIDDEN PAIRS OF ARCS as a decision problem](path-with-forbidden-pairs-of-arcs-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PATH WITH FORBIDDEN PAIRS OF ARCS belongs to NP](../part-04/path-with-forbidden-pairs-of-arcs-mem-np.md)
- [SAT reduces to PATH WITH FORBIDDEN PAIRS OF ARCS](../part-04/sat-dec-poly-many-one-red-path-with-forb-2.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
