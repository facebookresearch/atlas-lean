# BOOK THICKNESS AT MOST 2 is NP-complete

The decision problem [BOOK THICKNESS AT MOST 2](book-thickness-two-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [BOOK THICKNESS AT MOST 2 belongs to NP](book-thickness-two-mem-np.md), and [SAT reduces to BOOK THICKNESS AT MOST 2](sat-dec-poly-many-one-red-book-thickness.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Book Thickness Two Dec](book-thickness-two-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [BOOK THICKNESS AT MOST 2 belongs to NP](book-thickness-two-mem-np.md)
- [SAT reduces to BOOK THICKNESS AT MOST 2](sat-dec-poly-many-one-red-book-thickness.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Chung, Leighton and Rosenberg (1987), Corollary 4.4 (from Wigderson (1982)).
