# HIROIMONO (Goishi Hiroi) is NP-complete

The decision problem [HIROIMONO (Goishi Hiroi)](hiroimono-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HIROIMONO (Goishi Hiroi) belongs to NP](hiroimono-mem-np.md), and [3SAT reduces to HIROIMONO (Goishi Hiroi)](sat3-dec-poly-many-one-red-hiroimono.md), a reduction in the direction from 3SAT to this problem. Since 3SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Hiroimono Dec](hiroimono-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HIROIMONO (Goishi Hiroi) belongs to NP](hiroimono-mem-np.md)
- [3SAT reduces to HIROIMONO (Goishi Hiroi)](sat3-dec-poly-many-one-red-hiroimono.md)
- [3SAT is NP-complete](../../satisfiability/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Andersson (2007), Theorem 1.
