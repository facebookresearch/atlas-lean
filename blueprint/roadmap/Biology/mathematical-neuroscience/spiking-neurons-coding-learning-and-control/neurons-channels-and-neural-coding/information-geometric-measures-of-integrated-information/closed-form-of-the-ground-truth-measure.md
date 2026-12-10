# Closed form of the ground-truth measure

This page concerns the ground-truth measure of integrated information, defined when the common exterior influence on a system is observed, and asks for a closed form of it.

**Setting.** A system of $n$ units (for example neurons), indexed by $I = \{1, \dots, n\}$, has states $X = (X_1, \dots, X_n)$ at time $t$ and $Y = (Y_1, \dots, Y_n)$ at time $t+1$, with finite state spaces. For $i \in I$, $X_{I \setminus \{i\}} = (X_j)_{j \ne i}$. A common exterior influence $W$ with $m$ states is observed, and the joint law $P$ of $(X, W, Y)$ is strictly positive (the source restricts attention to strictly positive distributions throughout).

**Ground truth.** The law $P$ factors as $P(x)P(w)\prod_i P(y_i \mid x, w)$, i.e. the $Y_i$ are conditionally independent given $(X, W)$; these laws form the source's fully connected family $\mathcal E_f$. The extended split model is $\mathcal E = \{P : P(x, w, y) = P(x)P(w)\prod_i P(y_i \mid x_i, w)\}$, and $\Phi_T$ is the Kullback-Leibler divergence from $P$ to $\mathcal E$,
$$
\Phi_T = \inf_{Q \in \mathcal E} \sum_{x, w, y} P(x, w, y) \log \frac{P(x, w, y)}{Q(x, w, y)}.
$$
The conditional mutual information of $Y_i$ and $X_{I \setminus \{i\}}$ given $(X_i, W)$ under $P$ is
$$
I(Y_i ; X_{I \setminus \{i\}} \mid X_i, W) = \sum_{x, w, y_i} P(x, w, y_i) \log \frac{P(y_i \mid x, w)}{P(y_i \mid x_i, w)}.
$$

**Proposition.** For every strictly positive $P \in \mathcal E_f$,
$$
\Phi_T = \sum_{i=1}^n I(Y_i ; X_{I \setminus \{i\}} \mid X_i, W).
$$

## Expansion

With $W$ known, the KL projection onto the factorized family decomposes over units into conditional mutual informations.

## Sources

- C. Langer, N. Ay, "Complexity as Causal Information Integration", Entropy 22(10) (2020) 1107, Section 2.1.1, Proposition 2, <https://doi.org/10.3390/e22101107>, PMCID PMC7597220.
