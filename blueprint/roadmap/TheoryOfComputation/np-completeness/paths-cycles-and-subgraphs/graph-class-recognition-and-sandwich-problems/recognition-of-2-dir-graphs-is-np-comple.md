# RECOGNITION OF 2-DIR GRAPHS is NP-complete

The decision problem [RECOGNITION OF 2-DIR GRAPHS](two-dir-recognition-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [RECOGNITION OF 2-DIR GRAPHS belongs to NP](two-dir-recognition-mem-np.md), and [SAT reduces to RECOGNITION OF 2-DIR GRAPHS](sat-dec-poly-many-one-red-two-dir-recogn.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Two Dir Recognition Dec](two-dir-recognition-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [RECOGNITION OF 2-DIR GRAPHS belongs to NP](two-dir-recognition-mem-np.md)
- [SAT reduces to RECOGNITION OF 2-DIR GRAPHS](sat-dec-poly-many-one-red-two-dir-recogn.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Kratochvíl and Matoušek (1989), Theorem 1; Kratochvíl (1994); ISGCI, class "2-DIR".
