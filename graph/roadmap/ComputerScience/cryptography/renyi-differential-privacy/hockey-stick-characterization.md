# Differential privacy as a hockey-stick divergence bound

Let $\Omega$ be a countable set whose singletons are measurable, so that every subset of $\Omega$ is an event. Values lie in $[0, \infty]$, where $a - b$ is truncated subtraction, the positive part $\max(a - b, 0)$ for finite values.

1. For probability measures $P, Q$ on $\Omega$ and a real $\gamma \ge 1$, the *hockey-stick divergence* $E_\gamma(P \Vert Q) = \sup_{S \subseteq \Omega} \bigl(P(S) - \gamma Q(S)\bigr)$ equals $\sum_r \bigl(P(\{r\}) - \gamma Q(\{r\})\bigr)$, the sum over the outcomes $r$ of the positive parts of $P(\{r\}) - \gamma Q(\{r\})$.
2. Let $\mathrm{Adj}$ be a relation on a set $X$, $M$ a map from $X$ to the probability measures on $\Omega$, $\varepsilon$ real and $\delta \in [0, \infty]$. Then $M$ is $(\varepsilon, \delta)$-differentially private with respect to $\mathrm{Adj}$ if and only if $\sum_r \bigl(M(x)(\{r\}) - e^\varepsilon M(y)(\{r\})\bigr) \le \delta$ for all $x, y$ with $\mathrm{Adj}(x, y)$; for $\varepsilon \ge 0$, so that $e^\varepsilon \ge 1$, the sum is $E_{e^\varepsilon}(M(x) \Vert M(y))$.
3. In particular $M$ is $(\varepsilon, 0)$-differentially private with respect to $\mathrm{Adj}$ if and only if $M(x)(\{r\}) \le e^\varepsilon M(y)(\{r\})$ for all $x, y$ with $\mathrm{Adj}(x, y)$ and every outcome $r$: pure differential privacy is the pointwise likelihood-ratio bound.

## Remarks

Dwork and Roth (Definition 2.4) define $(\varepsilon, \delta)$-differential privacy for a randomized algorithm $M$ on histogram databases: $\Pr[M(x) \in S] \le e^\varepsilon \Pr[M(y) \in S] + \delta$ for all $S \subseteq \mathrm{Range}(M)$ and all $x, y$ with $\lVert x - y \rVert_1 \le 1$; Remark 3.2, with Definition 3.6, restates it as a bound on the $\delta$-approximate max divergence. Here the neighbouring relation is any relation, and the range is countable. Truncating the differences $P(S) - \gamma Q(S)$ at $0$ does not change their supremum, which is at least $0$, its value at $S = \emptyset$.

## Proof sketch

The supremum over events is attained at $S = \{r : P(r) > \gamma Q(r)\}$.

## Sources

- Cynthia Dwork and Aaron Roth, "The Algorithmic Foundations of Differential Privacy", Foundations and Trends in Theoretical Computer Science, 2014.
- Arpita Ghosh, Tim Roughgarden and Mukund Sundararajan, "Universally Utility-Maximizing Privacy Mechanisms", SIAM Journal on Computing, 2012.
