# Aggregate demand is continuous in the occupational choice economy

In the [occupational choice economy](../occupational-choice-economy/occupational-choice-economy.md), assume Assumption 1 and that consumption bundles are nonnegative. Let $q \gg 0$,
and suppose that for every $q'$ in some neighborhood of $q$ the map $n \mapsto x^n(q')$, defined outside the null set of individuals indifferent
between two or more occupations at $q'$, is $\mu$-measurable. Then aggregate demand $X$ is continuous at $q$.

Proof: choose a neighborhood $U$ of $q$ on which this measurability holds and on which every $q' = (\bar q', m')$ satisfies
$\bar q'_k \ge \bar q_k/2$ and $m_i/2 \le m'_i \le M$ for all $k$ and $i$, where $M = 1 + \max_i m_i$; in particular $q' \gg 0$ on $U$. For $q' \in U$ and
every individual $n$ not indifferent at $q'$, which by Assumption 1 is almost every $n$, the chosen bundle satisfies $c \ge 0$ and
$\bar q' \cdot c \le m'_i \le M$, so $0 \le c_k \le 2M/\bar q_k$, and $d^n$ has one entry $-1$ and the others $0$; hence $\|x^n(q')\| \le B$ for a constant $B$, which
is integrable because $\mu$ has total mass one. For every $n$ not indifferent at $q$, again almost every $n$, $x^n$ is continuous at $q$ by
Assumption 1. The [dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), applied along the
neighborhood filter of $q$ in Euclidean space, which is countably generated, gives $X(q') = \int x^n(q')\,d\mu(n) \to X(q)$ as $q' \to q$.

## Depends on

- [The occupational choice economy](../occupational-choice-economy/occupational-choice-economy.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Emmanuel Saez, "Direct or indirect tax instruments for redistribution: short-run versus long-run", *Journal of Public Economics* 88(3–4) (2004), 503–518, <https://doi.org/10.1016/S0047-2727(02)00222-0>, Section 3.2.1, Lemma 1 (the continuity of aggregate demand) and its proof in Appendix A, which applies dominated
  convergence to demands that are bounded for $q \gg 0$. The measurability of individual demand in $n$ and the nonnegativity of
  consumption, which the source uses without stating, are hypotheses here. The source's Lemma 1 also asserts the differentiability of $X$
  and the regularity of $V$; this page states only the continuity of $X$.
