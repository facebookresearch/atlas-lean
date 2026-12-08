# TATAMIBARI is NP-complete

The decision problem TATAMIBARI belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TATAMIBARI belongs to NP](tatamibari-mem-np.md), and [SAT reduces to TATAMIBARI](sat-dec-poly-many-one-red-tatamibari.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Tatamibari Dec](tatamibari-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TATAMIBARI belongs to NP](tatamibari-mem-np.md)
- [SAT reduces to TATAMIBARI](sat-dec-poly-many-one-red-tatamibari.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Adler, J. Bosboom, E. D. Demaine, M. L. Demaine, Q. C. Liu and J. Lynch, "Tatamibari is NP-complete", 10th International Conference on Fun with Algorithms (FUN 2021), LIPIcs 157 (2020), 1:1-1:24, doi:10.4230/LIPIcs.FUN.2021.1 (arXiv:2003.08331).
