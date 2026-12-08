# CLOSEST VECTOR PROBLEM is NP-complete

The CLOSEST VECTOR PROBLEM decision problem belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [CLOSEST VECTOR PROBLEM belongs to NP](closest-vector-mem-np.md), and [SAT reduces to CLOSEST VECTOR PROBLEM](sat-dec-poly-many-one-red-closest-vector.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [CLOSEST VECTOR PROBLEM as a decision problem](closest-vector-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [CLOSEST VECTOR PROBLEM belongs to NP](closest-vector-mem-np.md)
- [SAT reduces to CLOSEST VECTOR PROBLEM](sat-dec-poly-many-one-red-closest-vector.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. van Emde Boas, "Another NP-complete partition problem and the complexity of computing short vectors in a lattice", Report 81-04, Mathematisch Instituut, University of Amsterdam (1981), p. 2, problem NEAREST VECTOR and Theorem 2.
- D. Micciancio, "The shortest vector in a lattice is hard to approximate to within some constant", SIAM J. Comput. 30 (2001), 2008-2035, doi:10.1137/S0097539700373039, Sections 1-2 (the closest vector problem "was proved NP-hard to solve exactly by van Emde Boas", who calls it "Nearest Vector").
