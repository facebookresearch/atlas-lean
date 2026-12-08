# ZIG-ZAG NUMBERLINK is NP-complete

The decision problem ZIG-ZAG NUMBERLINK belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ZIG-ZAG NUMBERLINK belongs to NP](zig-zag-numberlink-mem-np.md), and [SAT reduces to ZIG-ZAG NUMBERLINK](sat-dec-poly-many-one-red-zig-zag-number.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Zig Zag Numberlink Dec](zig-zag-numberlink-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ZIG-ZAG NUMBERLINK belongs to NP](zig-zag-numberlink-mem-np.md)
- [SAT reduces to ZIG-ZAG NUMBERLINK](sat-dec-poly-many-one-red-zig-zag-number.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- A. Adcock, E. D. Demaine, M. L. Demaine, M. P. O'Brien, F. Reidl, F. Sánchez Villaamil, and B. D. Sullivan, "Zig-zag Numberlink is NP-complete", Journal of Information Processing 23(3) (2015), 239-245, doi:10.2197/ipsjjip.23.239 (arXiv:1410.5845, Definitions 1-4 and Theorem 1).
