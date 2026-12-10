# Phi_CII is at most the ground-truth measure

This page compares causal information integration, which treats the common exterior influence on a system as hidden, with the ground-truth measure, which uses the observed exterior influence, for the same system.

**Setting.** A system of $n$ units (for example neurons), indexed by $I = \{1, \dots, n\}$, has states $X = (X_1, \dots, X_n)$ at time $t$ and $Y = (Y_1, \dots, Y_n)$ at time $t+1$, with finite state spaces. A common exterior influence $W$ has $m$ states $w_1, \dots, w_m$. All laws are strictly positive (the source restricts attention to strictly positive distributions throughout).

**Causal information integration.** For a law $\tilde P$ on $Z = (X, Y)$, let
$$
\mathcal M_{CII}^m = \Big\{ P : P(z) = \sum_{j=1}^m Q(x)\, Q(w_j) \prod_{i=1}^n Q(y_i \mid x_i, w_j) \Big\}, \qquad \mathcal M_{CII} = \overline{\textstyle\bigcup_m \mathcal M_{CII}^m},
$$
where $Q$ ranges over laws of $(X, W, Y)$ with $W$ independent of $X$, and the bar denotes closure in the set of laws on $Z$. Then
$$
\Phi_{CII} = \inf_{Q \in \mathcal M_{CII}} D_Z(\tilde P \,\|\, Q),
$$
where $D_Z(P \,\|\, Q) = \sum_z P(z) \log \frac{P(z)}{Q(z)}$ is the Kullback-Leibler divergence of laws on $Z$.

**Ground truth.** If $W$ is observed and the joint law $P$ of $(X, W, Y)$ factors as $P(x)P(w)\prod_i P(y_i \mid x, w)$ (the source's fully connected family $\mathcal E_f$), then $\Phi_T$ is the Kullback-Leibler divergence from $P$ to the extended split model $\mathcal E = \{P : P(x, w, y) = P(x)P(w)\prod_i P(y_i \mid x_i, w)\}$,
$$
\Phi_T = \inf_{Q \in \mathcal E} \sum_{x, w, y} P(x, w, y) \log \frac{P(x, w, y)}{Q(x, w, y)}.
$$

**Proposition.** For every strictly positive $P \in \mathcal E_f$ whose marginal on $Z$ is $\tilde P$, $\Phi_{CII} \le \Phi_T$.

## Expansion

Minimizing over the unknown $W$ can only lower the value, which gives this bound.

## Sources

- C. Langer, N. Ay, "Complexity as Causal Information Integration", Entropy 22(10) (2020) 1107, Section 2.1.1, Proposition 3, <https://doi.org/10.3390/e22101107>, PMCID PMC7597220.
