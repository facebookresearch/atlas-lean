# Single-crossing value distributions have at most one graded interval

In a [common-value auction environment](common-value-auction-environments-with-unknown-information.md), with $\hat\Gamma$ and $E$ as for [the minmax information structure](the-minmax-information-structure.md), call $H$ *single crossing* if there is $\bar x \ge 0$ such that $\hat\Gamma \circ E^{-1}$ is convex on $[0, \bar x]$ and concave on $[\bar x, \infty)$. If $H$ is single crossing, there is at most one graded interval, and if there is one it is of the form $[0, x^*]$ with $x^* > 0$; then [the maxmin proportional auction](the-maxmin-proportional-auction.md) has $Q(x) = x/x^*$ on $[0, x^*]$ and $Q = 1$ above it, so that $q_i(m) = m_i/\max\{x^*, \sum_j m_j\}$.

## Proof sketch

Work in the variable $z = E(x)$, an increasing bijection of $[0, \infty)$, and write $f = \hat\Gamma \circ E^{-1}$, continuous with $f(0) = 0$. On a graded interval $[a, b]$ the concave envelope is the chord of $f$ between $a$ and $b$ and lies strictly above $f$ inside, so $[a, b]$ does not lie in $[\bar x, \infty)$, where $f$ is concave, and $a < \bar x$. Suppose $a > 0$ and let $a' = \min\{b, \bar x\}$. Convexity on $[0, a']$ and $f(0) = 0$ give $f(a) \le (a/a') f(a')$, and concavity of the envelope with $\operatorname{cav} f(0) \ge 0$ gives $\operatorname{cav} f(a) \ge (a/a')\operatorname{cav} f(a')$. If $a' < b$, then $\operatorname{cav} f(a') > f(a')$, so $\operatorname{cav} f(a) > f(a)$; if $a' = b$, equality at $a$ forces $f$ to be linear on $[0, b]$, so the envelope equals $f$ on $(a, b)$. Both contradict $[a, b]$ being graded, so $a = 0$, and two graded intervals would both start at $0$. On $[0, x^*]$, $C(0, x^*) = N/x^*$ and $D(0, x^*) = 0$ give $Q(x) = x/x^*$.

## Depends on

- [Common-value auction environments with unknown information](common-value-auction-environments-with-unknown-information.md)
- [The minmax information structure](the-minmax-information-structure.md)
- [The maxmin proportional auction](the-maxmin-proportional-auction.md)

## Proof depends on

None.

## Sources

- Benjamin Brooks and Songzi Du, "Optimal Auction Design with Common Values: An Informationally Robust Approach", Econometrica 89(3) (2021), 1313–1360, doi:10.3982/ECTA16297, Section 4.4, the definition of single crossing and the allocation that follows (pp. 1343–1344).
