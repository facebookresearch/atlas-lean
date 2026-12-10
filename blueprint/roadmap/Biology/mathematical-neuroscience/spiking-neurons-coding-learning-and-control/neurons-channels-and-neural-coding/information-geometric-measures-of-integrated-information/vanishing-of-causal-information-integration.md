# Vanishing of causal information integration

This page concerns causal information integration, the measure obtained from a split model with a hidden common exterior influence, and asks for which joint laws of two consecutive system states this measure vanishes.

**Setting.** A system of $n$ units (for example neurons), indexed by $I = \{1, \dots, n\}$, has states $X = (X_1, \dots, X_n)$ at time $t$ and $Y = (Y_1, \dots, Y_n)$ at time $t+1$, with finite state spaces and a strictly positive joint law $\tilde P$ on $Z = (X, Y)$ (the source restricts attention to strictly positive distributions throughout). An integrated-information measure is the Kullback-Leibler distance from $\tilde P$ to a **split model** $\mathcal M$ in which causal cross-connections $X_j \to Y_i$ ($j \ne i$) are removed,
$$
\Phi_{\mathcal M}(\tilde P) = \inf_{Q \in \mathcal M} D_Z(\tilde P \,\|\, Q),
$$
where $D_Z(P \,\|\, Q) = \sum_z P(z) \log \frac{P(z)}{Q(z)}$ is the Kullback-Leibler divergence of laws on $Z$.

**Causal information integration.** Add a hidden common exterior influence $W$ with $m$ states $w_1, \dots, w_m$, independent of $X$, and let
$$
\mathcal M_{CII}^m = \Big\{ P : P(z) = \sum_{j=1}^m Q(x)\, Q(w_j) \prod_{i=1}^n Q(y_i \mid x_i, w_j) \Big\}, \qquad \mathcal M_{CII} = \overline{\textstyle\bigcup_m \mathcal M_{CII}^m},
$$
where $Q$ ranges over laws of $(X, W, Y)$ with marginals $Q(x)$, $Q(w)$ and conditionals $Q(y_i \mid x_i, w)$. So $\mathcal M_{CII}^m$ consists of the marginals on $Z$, obtained by summing over the states of $W$, of laws factoring as $Q(x)Q(w)\prod_i Q(y_i \mid x_i, w)$, and the bar denotes closure in the set of laws on $Z$. Write $\Phi_{CII} = \Phi_{\mathcal M_{CII}}(\tilde P)$.

**Proposition.** For every strictly positive $\tilde P$ on $Z$, $\Phi_{CII} = 0$ iff $\tilde P$ is a limit of marginals of distributions factoring as $Q(x) Q(w) \prod_i Q(y_i \mid x_i, w)$.

## Expansion

Introducing the latent $W$ restores a graph: the split model is the marginal of a directed model with edges $X_i \to Y_i$ and $W \to Y_i$ only.

## Sources

- C. Langer, N. Ay, "Complexity as Causal Information Integration", Entropy 22(10) (2020) 1107, Section 2.1, Proposition 1, <https://doi.org/10.3390/e22101107>, PMCID PMC7597220.
