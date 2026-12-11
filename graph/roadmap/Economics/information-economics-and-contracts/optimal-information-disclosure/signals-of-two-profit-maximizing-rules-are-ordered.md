# Signals of two profit-maximizing rules are ordered

In [disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md), let $\langle \sigma, S \rangle$ and $\langle \sigma', S' \rangle$ be profit-maximizing disclosure rules. Then for every signal $s \in S$ and every signal $s' \in S'$, both sent with positive probability, the posterior payoffs $\mathbb{E}[(\pi, v) \mid s]$ and $\mathbb{E}[(\pi, v) \mid s']$ are ordered.

## Proof sketch

Relabel so that $S$ and $S'$ are disjoint, and let $\langle \sigma'', S \cup S' \rangle$ use each original rule with probability $\tfrac12$: $\sigma''_t(i) = \tfrac12 \sigma_t(i)$ for $t \in S$ and $\tfrac12 \sigma'_t(i)$ for $t \in S'$. Every signal keeps its posterior payoffs, so the Sender's payoff is the average of the two original payoffs, and the new rule is profit-maximizing too. By [the ordering of signals](profit-maximizing-disclosure-sends-ordered-signals.md), its signals, which include $s$ and $s'$, have ordered posterior payoffs.

## Depends on

- [Disclosure to a receiver with a uniform outside option](disclosure-to-a-receiver-with-a-uniform-outside-option.md)

## Proof depends on

- [Profit-maximizing disclosure sends ordered signals](profit-maximizing-disclosure-sends-ordered-signals.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Appendix A, Lemma 14 and its proof. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
