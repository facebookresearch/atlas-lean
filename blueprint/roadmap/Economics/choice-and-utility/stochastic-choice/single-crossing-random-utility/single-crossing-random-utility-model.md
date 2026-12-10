# Single-crossing random utility model

Let $(X, \succ)$ be a finite set with a strict linear order. A *stochastic choice function* is a map $\rho : X \times (2^X \setminus \{\emptyset\}) \to [0, 1]$ such that for every nonempty menu $A$: $\rho(x, A) > 0$ implies $x \in A$, and $\sum_{x \in A} \rho(x, A) = 1$.

Let $\mathcal P$ be the set of strict linear orders on $X$, and for $P \in \mathcal P$ let $b_P(A)$ be the $P$-greatest element of a nonempty menu $A$. A *random utility model* (RUM) is a probability distribution $\mu$ on $\mathcal P$; it induces the stochastic choice function $\rho_\mu(x, A) = \sum_{P \in \mathcal P :\, b_P(A) = x} \mu(P)$. Write $\mathcal P_\mu = \{P : \mu(P) > 0\}$ for its support.

A RUM $\mu$ is *single-crossing* (a SCRUM) when its support can be listed as $\mathcal P_\mu = \{P_1, \dots, P_T\}$ so that for all $x \succ y$ and all $s > t$, $x\,P_t\,y$ implies $x\,P_s\,y$: the ranking of each pair reverses at most once along the list, from the lower to the higher alternative. A *SCRUM stochastic choice function* is one of the form $\rho_\mu$ with $\mu$ a SCRUM.

## Depends on

None.

## Proof depends on

None: a definition has no proof.

## Sources

- J. Apesteguia, M. A. Ballester and J. Lu, "Single-crossing random utility models", *Econometrica* 85(2) (2017), 661–674, <https://doi.org/10.3982/ECTA14230>, Section 2 (stochastic choice functions, RUMs, the single-crossing condition).
