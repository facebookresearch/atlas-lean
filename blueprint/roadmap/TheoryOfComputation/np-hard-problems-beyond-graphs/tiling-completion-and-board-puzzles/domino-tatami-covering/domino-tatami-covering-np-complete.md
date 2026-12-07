# DOMINO TATAMI COVERING is NP-complete

The decision problem DOMINO TATAMI COVERING belongs to NP, and every decision problem in NP has
a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOMINO TATAMI COVERING belongs to NP](domino-tatami-covering-mem-np.md), and [SAT reduces to DOMINO TATAMI COVERING](sat-dec-poly-many-one-red-domino-tatami.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [DOMINO TATAMI COVERING as a decision problem](domino-tatami-covering-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DOMINO TATAMI COVERING belongs to NP](domino-tatami-covering-mem-np.md)
- [SAT reduces to DOMINO TATAMI COVERING](sat-dec-poly-many-one-red-domino-tatami.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Erickson and F. Ruskey, "Domino tatami covering is NP-complete", Combinatorial Algorithms (IWOCA 2013), Lecture Notes in Computer Science 8288 (2013), 140-149, doi:10.1007/978-3-642-45278-9_13 (arXiv:1305.6669), Definition 1.
