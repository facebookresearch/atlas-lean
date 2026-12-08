# COPELAND^α CONSTRUCTIVE CONTROL BY ADDING VOTERS is NP-complete for every rational $0 \le \alpha \le 1$

For every rational number $\alpha$ with $0 \le \alpha \le 1$, the COPELAND^α CONSTRUCTIVE CONTROL BY ADDING VOTERS decision problem with tie value $\alpha$ belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [COPELAND^α CONSTRUCTIVE CONTROL BY ADDING VOTERS belongs to NP for every rational `0 ≤ α ≤ 1`](copeland-constructive-control-by-adding-3-2.md), and [SAT reduces to COPELAND^α CONSTRUCTIVE CONTROL BY ADDING VOTERS for every rational `0 ≤ α ≤ 1`](sat-dec-poly-many-one-red-copeland-const.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [COPELAND^α CONSTRUCTIVE CONTROL BY ADDING VOTERS as a decision problem](copeland-constructive-control-by-adding-2.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [COPELAND^α CONSTRUCTIVE CONTROL BY ADDING VOTERS belongs to NP for every rational `0 ≤ α ≤ 1`](copeland-constructive-control-by-adding-3-2.md)
- [SAT reduces to COPELAND^α CONSTRUCTIVE CONTROL BY ADDING VOTERS for every rational `0 ≤ α ≤ 1`](sat-dec-poly-many-one-red-copeland-const.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Faliszewski, E. Hemaspaandra, L. A. Hemaspaandra and J. Rothe, "Llull and Copeland voting computationally resist bribery and constructive control", Journal of Artificial Intelligence Research 35 (2009), 275-341, doi:10.1613/jair.2697 (Definition 2.1; problem E-CCAV, Section 2.3.
- Theorem 4.17: for each rational $\alpha$ with $0 \le \alpha \le 1$, Copeland^α is resistant to constructive control via adding voters in the unique-winner model).
