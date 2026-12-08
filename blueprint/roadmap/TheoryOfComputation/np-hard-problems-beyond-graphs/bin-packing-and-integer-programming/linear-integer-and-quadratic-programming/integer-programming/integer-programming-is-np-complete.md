# INTEGER PROGRAMMING is NP-complete

The decision problem [INTEGER PROGRAMMING](integer-programming-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTEGER PROGRAMMING belongs to NP](integer-programming-mem-np.md), and [SAT reduces to INTEGER PROGRAMMING](sat-dec-poly-many-one-red-integer-progra.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Integer Programming Dec](integer-programming-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTEGER PROGRAMMING belongs to NP](integer-programming-mem-np.md)
- [SAT reduces to INTEGER PROGRAMMING](sat-dec-poly-many-one-red-integer-progra.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [MP1] INTEGER PROGRAMMING.
- R. M. Karp, "Reducibility among combinatorial problems", in *Complexity of Computer Computations* (R. E. Miller and J. W. Thatcher, eds.), Plenum Press (1972), 85-103, doi:10.1007/978-1-4684-2001-2_9.
- I. Borosh and L. B. Treybig, "Bounds on positive integral solutions of linear Diophantine equations", Proceedings of the American Mathematical Society 55 (1976), 299-304, doi:10.1090/S0002-9939-1976-0396605-3.
- C. H. Papadimitriou, "On the complexity of integer programming", Journal of the ACM 28 (1981), 765-768, doi:10.1145/322276.322287.
