# Triangular extremality for the optimal auction versus the anonymous reserve

For a single item and finitely many bidders with independent values, let $\mathrm{OPT}$ be the supremum of expected revenue over incentive-compatible, individually rational mechanisms and $\mathrm{AR}$ the supremum, over anonymous reserves $r \ge 0$, of the expected revenue of the second-price auction with reserve $r$. A triangular distribution $\mathrm{TRI}(v, q)$, with $v > 0$ and $0 < q \le 1$, has cumulative distribution function $\frac{(1-q)x}{(1-q)x + vq}$ for $0 \le x < v$ and $1$ for $x \ge v$: an atom of mass $q$ at $v$ above a continuous part, with a triangular revenue curve. Do triangular distributions give the same supremum of $\mathrm{OPT}/\mathrm{AR}$ as all independent regular distributions?

## What would settle it

This page fixes one precise form by two choices of its own, which the cited source does not make. It compares suprema and does not ask that one instance attain the worst case. It takes triangular distributions with finite parameters, $0 < v < \infty$ and $0 < q \le 1$, although the source's instances also use the limit of $\mathrm{TRI}(N, 1/N)$ as $N \to \infty$, whose distribution function is $x/(x+1)$. In this form: is the supremum of $\mathrm{OPT}/\mathrm{AR}$ over finite instances of independent triangular distributions equal to its supremum over finite instances of independent regular distributions with $\mathrm{AR} > 0$? A reduction that turns every such regular instance into triangular instances whose ratios come arbitrarily close to its own would settle it positively. A regular instance whose ratio is strictly greater than the supremum over triangular instances, for example greater than a proved upper bound on that supremum, would settle it negatively; exceeding each triangular instance's ratio is not enough, as that supremum need not be attained. A form that allows the limit distribution, or that asks for attainment by one instance, is a different question and must be stated as such.

## Status

The cited sources pose this as an open question in the versions cited; this page does not certify its present status. The supporting open-problem statement is older or its status evidence is incomplete; check later literature before relying on it.

Jin, Lu, Tang and Xiao conjecture that the worst case of the optimal auction against the anonymous reserve "is reached by a triangular instance" (their words; the form above asks only about suprema), on the grounds that on triangular instances sequential posted pricing earns exactly the optimal revenue; their instances with ratio above 2 use triangular distributions together with the limit distribution $x/(x+1)$. Jin, Lu, Qi, Tang and Xiao bound the ratio by the constant $C^* \approx 2.62$ and record that the tightness of that bound is unknown.

This page records the cited research question and asserts no theorem or present-status certification.

## Sources

- Yaonan Jin, Pinyan Lu, Zhihao Gavin Tang and Tao Xiao, *Tight Revenue Gaps among Simple Mechanisms*, SIAM Journal on Computing, doi:10.1137/19M126178X; author version arXiv:1804.00480v2 (2020), §2.1, Lemma 1, Theorem 3 and Remark 4 (§5), and Table 2 (§6). <https://arxiv.org/abs/1804.00480v2>
- Yaonan Jin, Pinyan Lu, Qi Qi, Zhihao Gavin Tang and Tao Xiao, *Tight Approximation Ratio of Anonymous Pricing*, Proceedings of the 51st ACM Symposium on Theory of Computing (2019), 674–685, doi:10.1145/3313276.3316331; author version arXiv:1811.00763v1, §1. <https://arxiv.org/abs/1811.00763v1>
