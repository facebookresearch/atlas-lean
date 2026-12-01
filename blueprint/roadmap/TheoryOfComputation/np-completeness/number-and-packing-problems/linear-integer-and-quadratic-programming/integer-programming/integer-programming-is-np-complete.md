# INTEGER PROGRAMMING is NP-complete

The decision problem [INTEGER PROGRAMMING](integer-programming-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [INTEGER PROGRAMMING belongs to NP](integer-programming-mem-np.md), and [SAT reduces to INTEGER PROGRAMMING](sat-dec-poly-many-one-red-integer-progra.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Integer Programming Dec](integer-programming-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [INTEGER PROGRAMMING belongs to NP](integer-programming-mem-np.md)
- [SAT reduces to INTEGER PROGRAMMING](sat-dec-poly-many-one-red-integer-progra.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [MP1]; Karp (1972); Borosh and Treybig (1976); Papadimitriou (1981).
