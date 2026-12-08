# COVERING INTEGER PROGRAMMING is NP-complete

The COVERING INTEGER PROGRAMMING decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COVERING INTEGER PROGRAMMING belongs to NP](covering-integer-programming-mem-np.md), and [SAT reduces to COVERING INTEGER PROGRAMMING](sat-dec-poly-many-one-red-covering-integ.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COVERING INTEGER PROGRAMMING as a decision problem](covering-integer-programming-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COVERING INTEGER PROGRAMMING belongs to NP](covering-integer-programming-mem-np.md)
- [SAT reduces to COVERING INTEGER PROGRAMMING](sat-dec-poly-many-one-red-covering-integ.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, web edition (2000), problem MINIMUM COVERING INTEGER PROGRAMMING (decision version).
- A. Srinivasan, "Improved approximation guarantees for packing and covering integer programs", SIAM Journal on Computing 29(2) (1999), 648-670, doi:10.1137/S0097539796314240, Definition 1.1 (STOC 1995 version, pp. 268-276, doi:10.1145/225058.225138).
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations* (R. E. Miller and J. W. Thatcher, eds.), Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (SET COVERING).
