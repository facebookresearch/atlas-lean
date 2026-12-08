# PRIME ATTRIBUTE NAME is NP-complete

The decision problem [PRIME ATTRIBUTE NAME](prime-attribute-name-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PRIME ATTRIBUTE NAME belongs to NP](prime-attribute-name-mem-np.md), and [SAT reduces to PRIME ATTRIBUTE NAME](sat-dec-poly-many-one-red-prime-attribut.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Prime Attribute Name Dec](prime-attribute-name-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PRIME ATTRIBUTE NAME belongs to NP](prime-attribute-name-mem-np.md)
- [SAT reduces to PRIME ATTRIBUTE NAME](sat-dec-poly-many-one-red-prime-attribut.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR28] PRIME ATTRIBUTE NAME, p. 232 (reference [Lucchesi and Osborn, 1977], printed "Osborne" there; transformation from MINIMUM CARDINALITY KEY), with the closure `F*` as defined in [SR26] MINIMUM CARDINALITY KEY, p. 232.
- C. L. Lucchesi and S. L. Osborn, "Candidate keys for relations", Journal of Computer and System Sciences 17 (1978), 270-279, doi:10.1016/0022-0000(78)90009-0.
