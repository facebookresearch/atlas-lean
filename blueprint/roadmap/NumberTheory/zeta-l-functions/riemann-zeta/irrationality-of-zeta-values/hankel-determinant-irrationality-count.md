# A Hankel-determinant bound on the number of irrational odd zeta values

For an odd integer $s\ge3$, let

$$
N(s)=\#\{k\in\mathbb Z:3\le k\le s,\ k\text{ odd},\ \zeta(k)\notin\mathbb Q\}.
$$

For every real $\varepsilon>0$, there exists an integer $S\ge3$ such that every odd integer $s\ge S$ satisfies

$$
N(s)\ge
\left(\sqrt{\frac{4\zeta(2)\zeta(3)}{\zeta(6)}}-\varepsilon\right)
\sqrt{\frac{s\log\log s}{\log s}}.
$$

All logarithms are natural. The leading constant is approximately $2.788258$. This is Theorem 1.1 of the November 2026 preprint of Fischler–Lai–Sprang–Zudilin; the bound counts irrational values and makes no corresponding linear-independence assertion.

## Depends on

- [The zeta series at integer arguments](zeta-series-at-integers.md)

## Proof depends on

The linear forms, denominator bounds, nonvanishing and determinant estimates below are the prerequisites to separate in an expansion.

## Expansion

Follow Sections 2–6 of the cited preprint. Separate the shifted rational-function linear forms and elimination of a hypothesized small set of irrational zeta values (Section 2), the Hankel determinant's denominator bound (Section 3), and its absolute-value bound (Section 4). Prove nonvanishing for at least one determinant size in the specified range using Hankel matrices associated with signed measures (Section 5); positivity of every determinant is not required. Combine the estimates and optimize the auxiliary parameters to obtain the exact constant (Section 6). The method is related to the $\zeta(5)$ argument, but the irrationality of $\zeta(5)$ is not a premise.

## Sources

- S. Fischler, L. Lai, J. Sprang and W. Zudilin, [*Many more odd zeta values are irrational*](https://arxiv.org/html/2611.16156v1), arXiv:2611.16156v1, 12 November 2026, Theorem 1.1 and the proof-strategy discussion immediately following it.
