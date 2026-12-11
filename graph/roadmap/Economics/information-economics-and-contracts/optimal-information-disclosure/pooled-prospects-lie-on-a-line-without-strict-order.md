# Prospects pooled by a profit-maximizing rule lie on a line and are not strictly ordered

In [disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md), let $\langle \sigma, S \rangle$ be a profit-maximizing disclosure rule and $s \in S$ a signal with $q_s > 0$. Then the payoffs $\{(\pi_i, v_i) : i \in P_s\}$ of the prospects in its pool lie on one straight line, and no two of them are strictly ordered; that is, the line is horizontal, vertical or of negative slope.

## Proof sketch

Write $y_i = (\pi_i, v_i)$, $w_i = p_i \sigma_s(i) / q_s > 0$ for $i \in P_s$, and $x = \sum_{i \in P_s} w_i y_i$, the posterior payoffs of $s$. Splitting $s$ into two signals $s_1, s_2$, sent for each $i \in P_s$ with masses $\varepsilon \mu_i$ and $p_i \sigma_s(i) - \varepsilon \mu_i$, where $\mu \in \Delta(P_s)$ and $\varepsilon > 0$ is small, gives a rule whose merge of $s_1$ and $s_2$ is the original rule. By [the merging identity](merging-two-signals-changes-the-senders-payoff.md), if the posteriors of $s_1$ and $s_2$ are strictly ordered the split rule earns strictly more, contradicting profit maximization. The posterior of $s_1$ is $z = \sum_i \mu_i y_i$, and that of $s_2$ is $x + \frac{\varepsilon}{q_s - \varepsilon}(x - z)$, so the two are strictly ordered as soon as $x - z$ has two nonzero coordinates of the same sign.

If the $y_i$ do not lie on one line, their affine span is the plane, so $(1, 1) = \sum_i c_i y_i$ for some reals $c_i$ with $\sum_i c_i = 0$; then $\mu_i = w_i - \delta c_i$ is a probability vector for small $\delta > 0$, and $x - z = \delta (1, 1)$. If they lie on one line but two of them, $y_a$ and $y_b$, are strictly ordered, put $\mu = w + \delta (e_b - e_a)$ for small $\delta > 0$; then $x - z = \delta (y_a - y_b)$, whose coordinates are nonzero and of the same sign. Either case gives a contradiction.

## Depends on

- [Disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md)

## Proof depends on

- [Merging two signals changes the sender's payoff by a product of differences](merging-two-signals-changes-the-senders-payoff.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section IV, Lemma 3 and its proof, which uses randomized disclosure (footnote 8). This page states that no two pooled prospects are strictly ordered, which includes vertical lines. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
