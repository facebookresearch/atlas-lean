# MAXIMUM n-TIMES COVERAGE is NP-complete

The decision problem [MAXIMUM $n$-TIMES COVERAGE](max-ntimes-coverage-dec.md) belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

For $n = 1$ and rows with entries $0$ and $1$ it contains maximum coverage, hence SET COVER.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MAXIMUM n-TIMES COVERAGE belongs to NP](max-ntimes-coverage-mem-np.md), and [SAT reduces to MAXIMUM n-TIMES COVERAGE](sat-dec-poly-many-one-red-max-ntimes-cov.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Maximum n-times coverage decision problem](max-ntimes-coverage-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MAXIMUM n-TIMES COVERAGE belongs to NP](max-ntimes-coverage-mem-np.md)
- [SAT reduces to MAXIMUM n-TIMES COVERAGE](sat-dec-poly-many-one-red-max-ntimes-cov.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Ge Liu, Alexander Dimitrakakis, Brandon Carter and David Gifford, "Maximum n-times coverage for vaccine design", International Conference on Learning Representations (ICLR 2022), arXiv:2101.10902.
