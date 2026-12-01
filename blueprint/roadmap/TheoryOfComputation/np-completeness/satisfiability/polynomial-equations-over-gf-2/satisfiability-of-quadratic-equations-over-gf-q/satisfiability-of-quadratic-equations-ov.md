# SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF[q] is NP-complete

The decision problem [SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF[q]](quadratic-equations-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF(q) belongs to NP](quadratic-equations-mem-np.md), and [SAT reduces to SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF(q)](sat-dec-poly-many-one-red-quadratic-equa-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Quadratic Equations Dec](quadratic-equations-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF(q) belongs to NP](quadratic-equations-mem-np.md)
- [SAT reduces to SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF(q)](sat-dec-poly-many-one-red-quadratic-equa-2.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MAXIMUM SATISFIABILITY OF QUADRATIC EQUATIONS OVER GF[Q]; Håstad, Phillips and Safra (1993), Theorem 4.2.
