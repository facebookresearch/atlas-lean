# PACKING INTEGER PROGRAMMING is NP-complete

The decision problem [PACKING INTEGER PROGRAMMING](packing-integer-programming-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PACKING INTEGER PROGRAMMING belongs to NP](packing-integer-programming-mem-np.md), and [SAT reduces to PACKING INTEGER PROGRAMMING](sat-dec-poly-many-one-red-packing-intege.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Packing Integer Programming Dec](packing-integer-programming-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PACKING INTEGER PROGRAMMING belongs to NP](packing-integer-programming-mem-np.md)
- [SAT reduces to PACKING INTEGER PROGRAMMING](sat-dec-poly-many-one-red-packing-intege.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MAXIMUM PACKING INTEGER PROGRAMMING (decision version).
- A. Srinivasan, "Improved approximations of packing and covering problems", Proc. 27th Annual ACM Symposium on Theory of Computing (1995), 268-276, doi:10.1145/225058.225138.
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations*, Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9 (SET PACKING is NP-complete).
