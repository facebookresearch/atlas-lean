# Optimal disclosure with two advertisers and an organic link

In [disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md), let there be three prospects with $\pi_1 > \pi_2 > \pi_3 = 0$ and $v_3 > v_1 > v_2$, and write $|Z_{i3}| = (\pi_i - \pi_3)(v_3 - v_i) > 0$ for $i = 1, 2$. Then every profit-maximizing disclosure rule, after merging signals with the same pool, has two signals $s_1$ and $s_2$: prospect $i \in \{1, 2\}$ is sent to $s_i$ with probability one, and prospect $3$ is sent to $s_1$ with mass $\beta_{31}$ and to $s_2$ with mass $\beta_{32} = p_3 - \beta_{31}$, where $\beta_{31} \in [0, p_3]$ is unique and given by

1. $\beta_{31} = p_3$ if $\big(p_1/(p_1 + p_3)\big)^2 |Z_{13}| \ge |Z_{23}|$;
2. $\beta_{31} = 0$ if $|Z_{13}| \le \big(p_2/(p_2 + p_3)\big)^2 |Z_{23}|$;
3. otherwise $\beta_{31} \in (0, p_3)$ is the solution of

    $$
    \dfrac{1 + \beta_{31}/p_1}{1 + \beta_{32}/p_2} = \sqrt{|Z_{13}| / |Z_{23}|}.
    $$

## Proof sketch

Prospects $1$ and $2$ are strictly ordered, and prospect $3$ is strictly to the NW of both. By [the collinearity of pooled prospects](pooled-prospects-lie-on-a-line-without-strict-order.md), no pool of a profit-maximizing rule contains $1$ and $2$, so every pool is a single prospect, $\{1, 3\}$ or $\{2, 3\}$; two signals with the same pool have ordered posteriors on a segment of negative slope, by [the ordering of signals](profit-maximizing-disclosure-sends-ordered-signals.md), so they coincide and can be merged. By [the merging identity](merging-two-signals-changes-the-senders-payoff.md), the Sender's payoff is then

$$
\sum_i p_i \pi_i v_i + g(\beta_{13}, \beta_{31})|Z_{13}| + g(\beta_{23}, \beta_{32})|Z_{23}|
$$

with $g(a, b) = ab/(a + b)$, where $\beta_{ij}$ is the mass of prospect $i$ pooled with $j$. Since $g$ is increasing in each argument when the other is positive, optimality forces $\beta_{13} = p_1$ whenever $\beta_{31} > 0$ and $\beta_{23} = p_2$ whenever $\beta_{32} > 0$, and setting them so changes nothing otherwise; and $\beta_{31} + \beta_{32} = p_3$, since revealing part of prospect $3$ alone does worse than pooling it. The remaining function of $\beta_{31}$,

$$
|Z_{13}|\, p_1 \beta_{31}/(p_1 + \beta_{31}) + |Z_{23}|\, p_2 (p_3 - \beta_{31})/(p_2 + p_3 - \beta_{31}),
$$

is strictly concave on $[0, p_3]$ with derivative

$$
|Z_{13}|\big(p_1/(p_1 + \beta_{31})\big)^2 - |Z_{23}|\big(p_2/(p_2 + p_3 - \beta_{31})\big)^2;
$$

the three cases are the sign conditions of this derivative at the end points and its zero in between.

## Depends on

- [Disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md)

## Proof depends on

- [Prospects pooled by a profit-maximizing rule lie on a line and are not strictly ordered](pooled-prospects-lie-on-a-line-without-strict-order.md)
- [Profit-maximizing disclosure sends ordered signals](profit-maximizing-disclosure-sends-ordered-signals.md)
- [Merging two signals changes the sender's payoff by a product of differences](merging-two-signals-changes-the-senders-payoff.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section VII, Example 3 and Lemma 10, with the proof of Lemma 10 in the Appendix. In the source prospects $1$ and $2$ are advertisers whose profits are virtual profits and prospect $3$ is an organic link, and the reduction to this problem uses the independent-advertiser lemma; this page states the problem directly with these profits and values. This page states the characterization from which the comparison of the bait's shares is read. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
