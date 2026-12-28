# The last transition on a past cylinder

Let $E$ be a compact metric space with its Borel sets, $x\in E$, and $(K_u)_{u\ge 0}$ Markov kernels on $E$ satisfying $K_{u+v}=K_uK_v$ for $u,v\ge 0$. Let $X$ be an $E$-valued process on a probability space $(\Omega,\mathcal A,P)$. Suppose that for every ordered list $0\le r_1<\cdots<r_m$, $m\ge 1$, the law of $(X_{r_1},\ldots,X_{r_m})$ is the finite chain law with starting parameter $x$: the first state has law $K_{r_1}(x,\cdot)$ and each subsequent transition uses $K_{r_j-r_{j-1}}$ for $2\le j\le m$. In particular, $X_0$ has law $K_0(x,\cdot)$, not necessarily $\delta_x$.

For $0\le r_1<\cdots<r_m=s<t$, a Borel set $B\subseteq E^m$ and a Borel set $C\subseteq E$, put $A=\{(X_{r_1},\ldots,X_{r_m})\in B\}$. Then

$$
P(A\cap\{X_t\in C\})=\int_A K_{t-s}(X_s, C)\,dP.
$$

## Depends on

- [Finite-dimensional law of a Markov semigroup from a starting point](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/finite-chain-law.md)

## Proof depends on

- [Appending one time to a finite chain law](../../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/map-init-last-finite-chain-law-snoc.md)

## Sources

- C. R. Shalizi with A. Kontorovich, [*Almost None of the Theory of Stochastic Processes*](https://stat.cmu.edu/~cshalizi/almost-none/v0.1.1/almost-none.pdf), version 0.1.1, 3 July 2010, §8.2, forward proof of Theorem 106, (8.7)–(8.10), pp. 63–64, for strictly increasing times.
