# One-species Poisson solutions iff first order

This page looks at stochastic mass-action reaction networks with a single species that start from a Poisson distribution. It asks for which such networks the law of the count can stay Poisson, with a parameter that changes in time.

**Setting.** Consider a reaction network with one species $S_1$. Its complexes are $y = n S_1$ with $n$ a nonnegative integer, so $\|y\|_1 = n$, and $\emptyset$ is the complex with $n = 0$. Its reactions are $y_k \to y_k'$, indexed by $k$, with rate constants $\kappa_k > 0$. The stochastic model $X_t \in \mathbb{Z}_{\ge 0}$ is the continuous-time Markov chain that counts $S_1$ at time $t \ge 0$, and $X_0$ is its initial state. Reaction $k$ changes the count by $\|y_k'\|_1 - \|y_k\|_1$ and uses the mass-action intensity $\lambda_k(x) = \kappa_k \frac{x!}{(x - \|y_k\|_1)!}$ when $x \ge \|y_k\|_1$, and $0$ otherwise.

**Definitions.** Let $P$ denote probability and $e$ Euler's number. A Poisson start is an initial law $P(X_0 = x) = e^{-\tilde c}\tilde c^{x}/x!$ for $x \in \mathbb{Z}_{\ge 0}$, with $\tilde c > 0$. A time-dependent Poisson solution is a deterministic function $c(t) > 0$ with $c(0) = \tilde c$ such that $P(X_t = x) = e^{-c(t)}c(t)^{x}/x!$ for all $x \in \mathbb{Z}_{\ge 0}$ and all $t \ge 0$. It is nontrivial when $c(t)$ is not constant in $t$. The network is first order when every complex $y$ has $\|y\|_1 \le 1$.

**Proposition.** For a one-species network, a nontrivial time-dependent Poisson solution exists from a Poisson start iff the network is first order, with complexes $\{\emptyset, S_1\}$.

## Sources

- David F. Anderson, David Schnoerr and Chaojie Yuan, "Time-dependent product-form Poisson distributions for reaction networks with higher order complexes", *Journal of Mathematical Biology* 80 (2020), 1919–1951, <https://doi.org/10.1007/s00285-020-01485-y>. Preprint version: arXiv:1904.11583 (2019), Proposition 4.1, <https://doi.org/10.48550/arXiv.1904.11583>.
