# MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS is NP-complete

The decision problem [MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS](minimizing-dummy-activities-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS belongs to NP](minimizing-dummy-activities-mem-np.md), and [SAT reduces to MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS](sat-dec-poly-many-one-red-minimizing-dum.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimizing Dummy Activities Dec](minimizing-dummy-activities-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS belongs to NP](minimizing-dummy-activities-mem-np.md)
- [SAT reduces to MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS](sat-dec-poly-many-one-red-minimizing-dum.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND44] MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS, p. 218.
- M. S. Krishnamoorthy and N. Deo, "Complexity of the minimum-dummy-activities problem in a PERT network", Networks 9 (1979), 189-194, doi:10.1002/net.3230090302.
