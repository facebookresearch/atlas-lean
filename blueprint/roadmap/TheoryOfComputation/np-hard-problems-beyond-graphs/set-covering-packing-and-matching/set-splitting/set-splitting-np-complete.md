# SET SPLITTING is NP-complete

The SET SPLITTING decision problem belongs to NP, and every
decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SET SPLITTING belongs to NP](set-splitting-mem-np.md), and [SAT reduces to SET SPLITTING](sat-dec-poly-many-one-red-set-splitting.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The SET SPLITTING decision problem](set-splitting-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SET SPLITTING belongs to NP](set-splitting-mem-np.md)
- [SAT reduces to SET SPLITTING](sat-dec-poly-many-one-red-set-splitting.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), SET SPLITTING (hypergraph 2-coloring); László Lovász, "Coverings and colorings of hypergraphs" (1973).
