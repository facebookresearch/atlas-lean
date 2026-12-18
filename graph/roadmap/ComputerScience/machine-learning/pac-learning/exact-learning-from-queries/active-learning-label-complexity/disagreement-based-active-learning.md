# Cohn–Atlas–Ladner disagreement-based selective sampling

Cohn, Atlas and Ladner introduced disagreement-based active learning, which queries a label only when the hypotheses consistent with the labels so far disagree on the new point, and showed that it never errs relative to passive learning in the realizable case.

**Theorem (Cohn–Atlas–Ladner, 1994).** Let $C$ be a concept class over $X$ with VC dimension $d < \infty$, let the target be $c \in C$ (realizable case), and let unlabeled points $x_1, x_2, \ldots$ arrive i.i.d. from a distribution $D$. The CAL algorithm maintains the version space $V_t = \{h \in C : h(x_s) = c(x_s) \text{ for all queried } s < t\}$ and, on arrival of $x_t$, requests its label if $x_t \in \mathrm{DIS}(V_t) = \{x : \exists h, h' \in V_t,\ h(x) \ne h'(x)\}$ and otherwise infers the label common to all of $V_t$. Then every inferred label is correct, so after $n \ge 1$ points every $h \in V_{n+1}$ is consistent with $c$ on all of $x_1, \ldots, x_n$; hence by the $\varepsilon$-net theorem, for $n \ge n_0(\varepsilon, \delta) = O\bigl(\frac1\varepsilon(d\log\frac1\varepsilon + \log\frac1\delta)\bigr)$, with probability at least $1 - \delta$ every $h \in V_{n+1}$ has error at most $\varepsilon$. The number of labels requested among the first $n$ points is at most $n$ and is often much smaller; for thresholds on $\mathbb{R}$ with continuous $D$ its expectation is $O(\log n)$.

## Expansion

Correctness of inferred labels: if all hypotheses of $V_t$ agree on $x_t$, then in particular the target, which lies in $V_t$, has that label. So the labeled sample constructed by CAL coincides with the fully labeled sample, and the $\varepsilon$-net theorem applies to the version space. For thresholds, the disagreement region at time $t$ is the interval between the largest negatively labeled and the smallest positively labeled point seen so far; a new point falls in it with probability equal to its $D$-mass, and since the points are exchangeable, the probability that $x_t$ lands strictly between the nearest previous points on either side of the threshold is at most $2/t$. Summing over $t \le n$ gives $O(\log n)$ expected queries.

Key unstated prerequisites needed before this node is ready for formalization:

- Version spaces and disagreement regions in the realizable setting.
- The $\varepsilon$-net theorem for consistent hypotheses.
- Exchangeability argument for the expected number of queries for thresholds.

## Depends on

- [The epsilon-net theorem](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-theorem.md)

## Proof depends on

- [The epsilon-net theorem](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-theorem.md)

## Sources

- D. Cohn, L. Atlas and R. Ladner, "Improving generalization with active learning", Machine Learning 15(2) (1994), 201–221, [doi:10.1023/A:1022673506211](https://doi.org/10.1023/A:1022673506211) (selective sampling in the region of uncertainty and its correctness).
