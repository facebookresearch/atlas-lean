# PATH WITH FORBIDDEN PAIRS is NP-complete for pairwise disjoint pairs on acyclic digraphs with in- and out-degree at most 2

PATH WITH FORBIDDEN PAIRS is NP-complete for pairwise disjoint pairs on acyclic digraphs with in- and out-degree at most 2: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PATH WITH FORBIDDEN PAIRS belongs to NP for pairwise disjoint pairs on acyclic digraphs with in- and out-degree at most 2](../part-04/path-with-disjoint-forbidden-pairs-mem-n.md), and [SAT reduces to PATH WITH FORBIDDEN PAIRS for pairwise disjoint pairs on acyclic digraphs with in- and out-degree at most 2](../part-04/sat-dec-poly-many-one-red-path-with-disj.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PATH WITH FORBIDDEN PAIRS with disjoint pairs, on acyclic digraphs of in- and out-degree as a decision problem](path-with-disjoint-forbidden-pairs-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PATH WITH FORBIDDEN PAIRS belongs to NP for pairwise disjoint pairs on acyclic digraphs with in- and out-degree at most 2](../part-04/path-with-disjoint-forbidden-pairs-mem-n.md)
- [SAT reduces to PATH WITH FORBIDDEN PAIRS for pairwise disjoint pairs on acyclic digraphs with in- and out-degree at most 2](../part-04/sat-dec-poly-many-one-red-path-with-disj.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [GT54], comment; Gabow, Maheshwari and Osterweil (1976).
