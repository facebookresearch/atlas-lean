# DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS is NP-complete

The DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS belongs to NP](deadlock-exposure-packet-switching-mem-n.md), and [SAT reduces to DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS](sat-dec-poly-many-one-red-deadlock-expos.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS as a decision problem](deadlock-exposure-packet-switching-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS belongs to NP](deadlock-exposure-packet-switching-mem-n.md)
- [SAT reduces to DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS](sat-dec-poly-many-one-red-deadlock-expos.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 5(4) (1984), 595-609, doi:10.1016/0196-6774(84)90010-5, problem DEADLOCK EXPOSURE IN PACKET SWITCHING NETWORKS.
- S. Toueg and K. Steiglitz, "Some complexity results in the design of deadlock-free packet switching networks", SIAM Journal on Computing 10(4) (1981), 702-712, doi:10.1137/0210053.
