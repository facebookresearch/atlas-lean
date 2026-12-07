# BRIDGE-CONNECTIVITY AUGMENTATION is NP-complete

The BRIDGE-CONNECTIVITY AUGMENTATION decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BRIDGE-CONNECTIVITY AUGMENTATION belongs to NP](bridge-connectivity-augmentation-mem-np.md), and [SAT reduces to BRIDGE-CONNECTIVITY AUGMENTATION](sat-dec-poly-many-one-red-bridge-connect.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BRIDGE-CONNECTIVITY AUGMENTATION as a decision problem](bridge-connectivity-augmentation-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BRIDGE-CONNECTIVITY AUGMENTATION belongs to NP](bridge-connectivity-augmentation-mem-np.md)
- [SAT reduces to BRIDGE-CONNECTIVITY AUGMENTATION](sat-dec-poly-many-one-red-bridge-connect.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND18] BICONNECTIVITY AUGMENTATION, p. 210, comment: "The related problem in which G' must be bridge connected, i.e., cannot be disconnected by removing a single edge, is also NP-complete".
- K. P. Eswaran and R. E. Tarjan, "Augmentation problems", SIAM Journal on Computing 5 (1976), 653-665, doi:10.1137/0205044.
