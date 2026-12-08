# SIMULTANEOUS INCONGRUENCES is NP-complete

The decision problem [SIMULTANEOUS INCONGRUENCES](simultaneous-incongruences-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SIMULTANEOUS INCONGRUENCES belongs to NP](simultaneous-incongruences-mem-np.md), and [SAT reduces to SIMULTANEOUS INCONGRUENCES](sat-dec-poly-many-one-red-simultaneous-i.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Simultaneous Incongruences Dec](simultaneous-incongruences-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SIMULTANEOUS INCONGRUENCES belongs to NP](simultaneous-incongruences-mem-np.md)
- [SAT reduces to SIMULTANEOUS INCONGRUENCES](sat-dec-poly-many-one-red-simultaneous-i.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [AN2] SIMULTANEOUS INCONGRUENCES.
- L. J. Stockmeyer and A. R. Meyer, "Word problems requiring exponential time (preliminary report)", Proceedings of the 5th Annual ACM Symposium on Theory of Computing (STOC 1973), 1-9, doi:10.1145/800125.804029.
