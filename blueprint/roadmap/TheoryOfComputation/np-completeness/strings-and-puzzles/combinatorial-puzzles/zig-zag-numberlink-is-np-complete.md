# ZIG-ZAG NUMBERLINK is NP-complete

The decision problem [ZIG-ZAG NUMBERLINK](zig-zag-numberlink-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ZIG-ZAG NUMBERLINK belongs to NP](zig-zag-numberlink-mem-np.md), and [SAT reduces to ZIG-ZAG NUMBERLINK](sat-dec-poly-many-one-red-zig-zag-number.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Zig Zag Numberlink Dec](zig-zag-numberlink-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ZIG-ZAG NUMBERLINK belongs to NP](zig-zag-numberlink-mem-np.md)
- [SAT reduces to ZIG-ZAG NUMBERLINK](sat-dec-poly-many-one-red-zig-zag-number.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Adcock, Demaine, Demaine, O'Brien, Reidl, Sánchez Villaamil, and Sullivan (2015), Theorem 1.
