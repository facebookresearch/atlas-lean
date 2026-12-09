# Profit-maximizing disclosure is monotone

In [disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md), let $\langle \sigma, S \rangle$ be a profit-maximizing disclosure rule, $s, s' \in S$ two signals sent with positive probability, and $i \in P_s$, $i' \in P_{s'}$ two prospects with $(\pi_{i'}, v_{i'}) \ge (\pi_i, v_i)$ componentwise and $(\pi_{i'}, v_{i'}) \ne (\pi_i, v_i)$. Then either

$$
(\mathbb{E}[\pi \mid s'], \mathbb{E}[v \mid s']) \ge (\mathbb{E}[\pi \mid s], \mathbb{E}[v \mid s])
$$

componentwise, or the rule obtained by merging $s$ and $s'$ into one signal is also profit-maximizing.

## Proof sketch

Write $x, x'$ for the payoffs of $i, i'$ and $y, y'$ for the posterior payoffs of $s, s'$. By [the ordering of signals](profit-maximizing-disclosure-sends-ordered-signals.md), $y$ and $y'$ are ordered. If merging $s$ and $s'$ is not optimal then, by [the merging identity](merging-two-signals-changes-the-senders-payoff.md), $y$ and $y'$ are strictly ordered; suppose, for a contradiction, that $y' < y$ in both coordinates. If $y = x$, then $y' < x \le x'$, and if $y' = x'$, then $x \le x' < y$; either way one pooling segment contains two strictly ordered points, which [the collinearity of pooled prospects](pooled-prospects-lie-on-a-line-without-strict-order.md) rules out. Otherwise the lines through $x, y$ and through $x', y'$ are not increasing, by the same result, and they differ because $y' < y$; together with $x' \ge x$ this forces the segments $[x, y]$ and $[x', y']$ to meet at a point $C$. Since $y$ and $y'$ lie in the pooling segments of $s$ and $s'$, there are $j \in P_s$ and $j' \in P_{s'}$ such that $[x, (\pi_j, v_j)]$ and $[x', (\pi_{j'}, v_{j'})]$ meet at $C$, in the interior of at least one of them because $x \ne x'$. This contradicts [the non-crossing of pooling segments](pooling-segments-of-a-profit-maximizing-rule-do-not-cross.md).

## Depends on

- [Disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md)

## Proof depends on

- [Profit-maximizing disclosure sends ordered signals](profit-maximizing-disclosure-sends-ordered-signals.md)
- [Merging two signals changes the sender's payoff by a product of differences](merging-two-signals-changes-the-senders-payoff.md)
- [Prospects pooled by a profit-maximizing rule lie on a line and are not strictly ordered](pooled-prospects-lie-on-a-line-without-strict-order.md)
- [Pooling segments of a profit-maximizing rule do not cross](pooling-segments-of-a-profit-maximizing-rule-do-not-cross.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section IV, Lemma 5 and its proof. The source's "it is optimal to pool the two signals" is stated here as optimality of the merged rule. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
