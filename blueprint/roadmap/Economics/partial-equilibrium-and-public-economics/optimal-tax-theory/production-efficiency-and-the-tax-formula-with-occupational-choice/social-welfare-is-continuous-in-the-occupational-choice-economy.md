# Social welfare is continuous in the occupational choice economy

In the [occupational choice economy](../occupational-choice-economy/occupational-choice-economy.md), let $q \gg 0$, and suppose that for every $q'$ in some neighborhood of $q$ the map
$n \mapsto \lambda(n)\,V^n(q')$ is $\mu$-integrable, so that $V(q')$ is finite, and that $V^n$ is continuous at $q$ for almost every $n$. Then social
welfare $V$ is continuous at $q$.

Proof: lowering a consumer price or raising an after-tax income enlarges every budget set $\{c \ge 0 : \bar q \cdot c \le m_i\}$, so each $V^n(\bar q, m)$ is
nonincreasing in $\bar q$ and nondecreasing in $m$. Choose $\delta > 0$ such that the box $\{q' : |q'_j - q_j| \le \delta \text{ for all } j\}$ lies in the
neighborhood and in $\{q' \gg 0\}$, and let $q^+ = (\bar q - \delta\mathbf{1}, m + \delta\mathbf{1})$ and $q^- = (\bar q + \delta\mathbf{1}, m - \delta\mathbf{1})$ be its best and worst corners. For
$q'$ in the box, $V^n(q^-) \le V^n(q') \le V^n(q^+)$, so $|\lambda(n)\,V^n(q')| \le \lambda(n)\big(|V^n(q^-)| + |V^n(q^+)|\big)$, an integrable function of $n$ because
$\lambda \ge 0$ and $\lambda V^n$ is integrable at $q^\pm$. The [dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md),
applied along the neighborhood filter of $q$, gives $V(q') \to V(q)$ as $q' \to q$.

## Depends on

- [The occupational choice economy](../occupational-choice-economy/occupational-choice-economy.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Emmanuel Saez, "Direct or indirect tax instruments for redistribution: short-run versus long-run", *Journal of Public Economics* 88(3–4) (2004), 503–518, <https://doi.org/10.1016/S0047-2727(02)00222-0>, Section 3.1 (the continuity of each $V^n$ at switching points) and Section 3.2.1, Lemma 1 (the continuity of social
  welfare) with its proof in Appendix A. The domination by the corner values of $V^n$ is this page's argument; the finiteness of $V$ near
  $q$, which the source's welfare function (4) presupposes, is a hypothesis.
