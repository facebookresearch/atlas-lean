# ADDITIONAL KEY is NP-complete

The decision problem [ADDITIONAL KEY](additional-key-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ADDITIONAL KEY belongs to NP](additional-key-mem-np.md), and [SAT reduces to ADDITIONAL KEY](sat-dec-poly-many-one-red-additional-key.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Additional Key Dec](additional-key-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ADDITIONAL KEY belongs to NP](additional-key-mem-np.md)
- [SAT reduces to ADDITIONAL KEY](sat-dec-poly-many-one-red-additional-key.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR27] ADDITIONAL KEY, p. 232 (reference [Beeri and Bernstein, 1978]; transformation from HITTING SET), with the closure `F*` as defined in [SR26] MINIMUM CARDINALITY KEY, p. 232.
- C. Beeri and P. A. Bernstein, "Computational problems related to the design of normal form relational schemas", ACM Transactions on Database Systems 4 (1979), 30-59, doi:10.1145/320064.320066.
