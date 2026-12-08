# RAINBOW CONNECTION NUMBER AT MOST 2 is NP-complete

The decision problem [RAINBOW CONNECTION NUMBER AT MOST 2](rainbow-connection-two-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RAINBOW CONNECTION NUMBER AT MOST 2 belongs to NP](rainbow-connection-two-mem-np.md), and [SAT reduces to RAINBOW CONNECTION NUMBER AT MOST 2](sat-dec-poly-many-one-red-rainbow-connec.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Rainbow Connection Two Dec](rainbow-connection-two-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RAINBOW CONNECTION NUMBER AT MOST 2 belongs to NP](rainbow-connection-two-mem-np.md)
- [SAT reduces to RAINBOW CONNECTION NUMBER AT MOST 2](sat-dec-poly-many-one-red-rainbow-connec.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Chakraborty, E. Fischer, A. Matsliah, and R. Yuster, "Hardness and algorithms for rainbow connection", Journal of Combinatorial Optimization 21(3) (2011), 330-347, doi:10.1007/s10878-009-9250-9.
