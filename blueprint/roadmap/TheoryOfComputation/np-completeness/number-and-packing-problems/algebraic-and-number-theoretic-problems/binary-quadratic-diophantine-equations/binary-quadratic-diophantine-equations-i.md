# BINARY QUADRATIC DIOPHANTINE EQUATIONS is NP-complete

The decision problem [BINARY QUADRATIC DIOPHANTINE EQUATIONS](binary-quadratic-diophantine-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BINARY QUADRATIC DIOPHANTINE EQUATIONS belongs to NP](binary-quadratic-diophantine-mem-np.md), and [SAT reduces to BINARY QUADRATIC DIOPHANTINE EQUATIONS](sat-dec-poly-many-one-red-binary-quadrat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Binary Quadratic Diophantine Dec](binary-quadratic-diophantine-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BINARY QUADRATIC DIOPHANTINE EQUATIONS belongs to NP](binary-quadratic-diophantine-mem-np.md)
- [SAT reduces to BINARY QUADRATIC DIOPHANTINE EQUATIONS](sat-dec-poly-many-one-red-binary-quadrat.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Lagarias (1979), Theorem 1.2(ii); Manders and Adleman (1978); Garey and Johnson (1979), [AN8] (the special form).
