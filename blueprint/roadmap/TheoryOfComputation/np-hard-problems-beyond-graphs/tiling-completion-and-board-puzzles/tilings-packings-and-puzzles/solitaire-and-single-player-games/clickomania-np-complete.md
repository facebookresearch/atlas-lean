# CLICKOMANIA (SAMEGAME) is NP-complete

The decision problem CLICKOMANIA (SAMEGAME) belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLICKOMANIA (SAMEGAME) belongs to NP](clickomania-mem-np.md), and [SAT reduces to CLICKOMANIA (SAMEGAME)](sat-dec-poly-many-one-red-clickomania.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Clickomania Dec](clickomania-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLICKOMANIA (SAMEGAME) belongs to NP](clickomania-mem-np.md)
- [SAT reduces to CLICKOMANIA (SAMEGAME)](sat-dec-poly-many-one-red-clickomania.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. C. Biedl, E. D. Demaine, M. L. Demaine, R. Fleischer, L. Jacobsen and J. I. Munro, "The complexity of Clickomania", in R. J. Nowakowski (ed.), *More Games of No Chance*, MSRI Publications 42, Cambridge University Press (2002), 389-404, doi:10.1017/9781316135167.029, arXiv:cs/0107031.
