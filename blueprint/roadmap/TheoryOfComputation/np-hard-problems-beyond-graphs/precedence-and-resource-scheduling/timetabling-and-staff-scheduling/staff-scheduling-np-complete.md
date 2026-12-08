# STAFF SCHEDULING is NP-complete

The decision problem STAFF SCHEDULING belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STAFF SCHEDULING belongs to NP](staff-scheduling-mem-np.md), and [SAT reduces to STAFF SCHEDULING](sat-dec-poly-many-one-red-staff-scheduli.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [STAFF SCHEDULING as a decision problem](staff-scheduling-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STAFF SCHEDULING belongs to NP](staff-scheduling-mem-np.md)
- [SAT reduces to STAFF SCHEDULING](sat-dec-poly-many-one-red-staff-scheduli.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS20] STAFF SCHEDULING (reference: [Garey and Johnson, ----], unpublished; transformation from X3C), p. 243.
- J. J. Bartholdi, J. B. Orlin and H. D. Ratliff, "Cyclic scheduling via integer programs with circular ones", Operations Research 28 (1980), 1074-1085, doi:10.1287/opre.28.5.1074 (the polynomial case of the comment).
