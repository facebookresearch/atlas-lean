# DELIVERY VAN ROUTING is NP-complete

The DELIVERY VAN ROUTING decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DELIVERY VAN ROUTING belongs to NP](delivery-van-routing-mem-np.md), and [3SAT reduces to DELIVERY VAN ROUTING](sat3-dec-poly-many-one-red-delivery-van.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DELIVERY VAN ROUTING as a decision problem](delivery-van-routing-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DELIVERY VAN ROUTING belongs to NP](delivery-van-routing-mem-np.md)
- [3SAT reduces to DELIVERY VAN ROUTING](sat3-dec-poly-many-one-red-delivery-van.md)
- [3SAT is NP-complete](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 3 (1982), 381-395, doi:10.1016/0196-6774(82)90032-3, problem [4] DELIVERY VAN ROUTING (reference: H. Boers, "The 'race graph': an NP-complete problem", manuscript, 1982, not available; transformation from 3SAT).
