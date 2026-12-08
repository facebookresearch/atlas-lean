# EXISTENTIAL PRESBURGER ARITHMETIC is NP-complete

The decision problem [EXISTENTIAL PRESBURGER ARITHMETIC](existential-presburger-arithmetic-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [EXISTENTIAL PRESBURGER ARITHMETIC belongs to NP](existential-presburger-arithmetic-mem-np.md), and [SAT reduces to EXISTENTIAL PRESBURGER ARITHMETIC](sat-dec-poly-many-one-red-existential-pr.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Existential Presburger Arithmetic Dec](existential-presburger-arithmetic-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [EXISTENTIAL PRESBURGER ARITHMETIC belongs to NP](existential-presburger-arithmetic-mem-np.md)
- [SAT reduces to EXISTENTIAL PRESBURGER ARITHMETIC](sat-dec-poly-many-one-red-existential-pr.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- B. Scarpellini, "Complexity of subcases of Presburger arithmetic", Transactions of the American Mathematical Society 284 (1984), 203-218, doi:10.1090/S0002-9947-1984-0742421-9 (Section 7, Corollary 1, and Fact 1 of Section 5).
