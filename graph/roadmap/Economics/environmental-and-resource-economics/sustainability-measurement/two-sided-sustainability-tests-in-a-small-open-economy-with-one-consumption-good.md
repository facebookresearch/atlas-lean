# Two-sided sustainability tests in a small open economy with one consumption good

Take the economy of [one-sided unsustainability tests](one-sided-unsustainability-tests.md) with a single consumption good: a path of the economy (any path, not necessarily optimal) gives at each time $s$ consumption $C^\ast(s) \in \mathbb R$, net investment $I^\ast(s) \in \mathbb R^n$ and stocks $K(s) \in \mathbb R^n$; consumption is the numeraire ($P = 1$), $Q(s) \in \mathbb R^n$ are real investment prices, and [green NNP](green-nnp-equals-the-interest-weighted-present-value-of-consumption.md) is $Y = C^\ast + Q\cdot I^\ast$. Fix a production correspondence $S$, giving for each stock $k$ the set $S(k)$ of attainable consumption–investment pairs, a utility function $U$ and a discount rate $\rho$. A continuation from stock $k$ at time $t$ is feasible if its stocks equal $k$ at $t$, its consumption is continuous on $[t, \infty)$, its discounted utility $U(c(s))\,e^{-\rho(s - t)}$ is integrable on $[t, \infty)$, and for every $s \ge t$ its stocks have derivative (from the right at $t$) equal to its investment and its consumption–investment pair lies in $S$ of its stock. Let $C^m(t)$, the maximum sustainable consumption at $t$, be the greatest $c$ such that some feasible continuation from $K(t)$ at time $t$ has consumption at least $c$ at every $s \ge t$; the theorem assumes this greatest value exists. Call the economy *sustainable in consumption at $t$* if $C^\ast(t) \le C^m(t)$.

**Theorem.** Let $t \ge 0$, suppose that $Y$ has a derivative $\dot Y(t)$ at $t$, taken within $[0, \infty)$, and suppose that $C^m(t) = Y(t)$. Then:

1. $Q(t)\cdot I^\ast(t) \ge 0$ if and only if $C^\ast(t) \le C^m(t)$, and the same holds with strict inequalities;
2. if moreover $\dot Y = R\,Q\cdot I^\ast$ at $t$ with $R > 0$, then $\dot Y(t) \ge 0$ if and only if $C^\ast(t) \le C^m(t)$.

## Sources

- J. C. V. Pezzey, "One-sided sustainability tests with amenities, and changes in technology, trade and population", *Journal of Environmental Economics and Management* 48(1):613–631, 2004, <https://doi.org/10.1016/j.jeem.2003.10.002>; version of record: Section 2.3, the paragraph after Proposition 2 on small open economies with one consumption good, printed p. 619.
