# BUS ROUTING is NP-complete

The BUS ROUTING decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BUS ROUTING belongs to NP](bus-routing-mem-np.md), and [SAT reduces to BUS ROUTING](sat-dec-poly-many-one-red-bus-routing.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [BUS ROUTING as a decision problem](bus-routing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BUS ROUTING belongs to NP](bus-routing-mem-np.md)
- [SAT reduces to BUS ROUTING](sat-dec-poly-many-one-red-bus-routing.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide" (fifth edition), Journal of Algorithms 3 (1982), 381-395, doi:10.1016/0196-6774(82)90032-3, problem [1] BUS ROUTING (reference: Rock; transformation from HAMILTONIAN PATH).
- H. Rock, "Bus routing problems on acyclic networks", in J. R. Mühlbacher (ed.), Proc. 7th Conf. on Graph Theoretic Concepts in Computer Science, C. Hanser Verlag, Vienna (1982), 99-113, as cited by the column (Rock's paper was not available; the column records the result and its attribution).
