# MAXIMUM BISECTION ON PLANAR GRAPHS is NP-complete

The decision problem MAXIMUM BISECTION ON PLANAR GRAPHS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM BISECTION on planar graphs belongs to NP](max-bisection-planar-mem-np.md), and [SAT reduces to MAXIMUM BISECTION on planar graphs](sat-dec-poly-many-one-red-max-bisection.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [MAXIMUM BISECTION ON PLANAR GRAPHS as a decision problem](max-bisection-planar-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM BISECTION on planar graphs belongs to NP](max-bisection-planar-mem-np.md)
- [SAT reduces to MAXIMUM BISECTION on planar graphs](sat-dec-poly-many-one-red-max-bisection.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- K. Jansen, M. Karpinski, A. Lingas, and E. Seidel, "Polynomial time approximation schemes for MAX-BISECTION on planar and geometric graphs", SIAM Journal on Computing 35 (2005), 110-119, doi:10.1137/S009753970139567X (NP-hardness of exact MAX-BISECTION on planar graphs, credited there to M. Jerrum, personal communication).
- J. Díaz and M. Kamiński, "MAX-CUT and MAX-BISECTION are NP-hard on unit disk graphs", Theoretical Computer Science 377 (2007), 271-276, doi:10.1016/j.tcs.2007.02.013 (records the result: "max-bisection remains NP-hard on planar graphs (result of Jerrum presented in [JKLS])").
- ISGCI, class "planar" (gc_43), problem Maximum bisection, NP-complete.
