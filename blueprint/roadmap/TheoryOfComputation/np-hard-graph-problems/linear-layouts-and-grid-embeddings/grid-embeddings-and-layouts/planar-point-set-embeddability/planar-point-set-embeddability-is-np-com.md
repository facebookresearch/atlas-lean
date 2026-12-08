# PLANAR POINT-SET EMBEDDABILITY is NP-complete

The decision problem [PLANAR POINT-SET EMBEDDABILITY](point-set-embeddability-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLANAR POINT-SET EMBEDDABILITY belongs to NP](point-set-embeddability-mem-np.md), and [SAT reduces to PLANAR POINT-SET EMBEDDABILITY](sat-dec-poly-many-one-red-point-set-embe.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Point Set Embeddability Dec](point-set-embeddability-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLANAR POINT-SET EMBEDDABILITY belongs to NP](point-set-embeddability-mem-np.md)
- [SAT reduces to PLANAR POINT-SET EMBEDDABILITY](sat-dec-poly-many-one-red-point-set-embe.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Cabello, "Planar embeddability of the vertices of a graph using a fixed point set is NP-hard", Journal of Graph Algorithms and Applications 10 (2006), 353-363, doi:10.7155/jgaa.00132 (Theorem 1).
