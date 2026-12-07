# HERUGOLF is NP-complete

The decision problem HERUGOLF belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HERUGOLF belongs to NP](herugolf-mem-np.md), and [SAT reduces to HERUGOLF](sat-dec-poly-many-one-red-herugolf.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Herugolf Dec](herugolf-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HERUGOLF belongs to NP](herugolf-mem-np.md)
- [SAT reduces to HERUGOLF](sat-dec-poly-many-one-red-herugolf.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. Iwamoto, M. Haruishi and T. Ibusuki, "Computational complexity of Herugolf and Makaro", IEICE Transactions on Fundamentals of Electronics, Communications and Computer Sciences E102-A(9) (2019), 1118-1125, doi:10.1587/transfun.E102.A.1118.
- Nikoli, Herugolf rules, https://www.nikoli.co.jp/en/puzzles/herugolf/ (Japanese: https://www.nikoli.co.jp/ja/puzzles/herugolf/).
