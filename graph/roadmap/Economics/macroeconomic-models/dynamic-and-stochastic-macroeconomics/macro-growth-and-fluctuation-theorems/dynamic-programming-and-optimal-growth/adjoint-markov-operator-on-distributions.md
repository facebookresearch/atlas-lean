# Adjoint Markov operator on distributions

The adjoint Markov operator pushes a probability distribution of the state forward one period under a transition function; its fixed points are the invariant distributions, and stability of a stochastic economy means convergence of its iterates to a unique fixed point.

**Setting.** Let $(S,\mathcal{S})$ be a measurable space and $\mathcal{P}(S)$ the set of probability measures on it. A transition function is a map $Q:S\times\mathcal{S}\to[0,1]$ such that $Q(x,\cdot)\in\mathcal{P}(S)$ for each $x\in S$ and $Q(\cdot,A)$ is measurable for each $A\in\mathcal{S}$.

**Definition (Adjoint operator).** The adjoint Markov operator of $Q$ is $T^*:\mathcal{P}(S)\to\mathcal{P}(S)$,

$$
(T^*\mu)(A)=\int_S Q(x,A)\,\mu(dx),\qquad A\in\mathcal{S}.
$$

The Markov operator on bounded measurable functions is $(Tf)(x)=\int_S f(y)\,Q(x,dy)$, and the two are dual:

$$
\int_S Tf\,d\mu=\int_S f\,d(T^*\mu).
$$

A measure $\mu^*\in\mathcal{P}(S)$ is invariant if $T^*\mu^*=\mu^*$. The process is globally stable if it has exactly one invariant measure $\mu^*$ and $(T^*)^m\mu\to\mu^*$ as $m\to\infty$ for every $\mu\in\mathcal{P}(S)$, in the topology stated by each result (weak convergence when $S$ is a metric space, total variation otherwise).

**Conventions.** If $x_{t+1}=g(x_t,z_{t+1})$ with $g$ jointly measurable and independent and identically distributed shocks $z_t$ of law $\nu$, the next shock $z_{t+1}$ being independent of the current state $x_t$, then $Q(x,A)=\nu\{z:\ g(x,z)\in A\}$, and $T^*\mu$ is the law of $x_{t+1}$ when $x_t$ has law $\mu$. The kernel has the Feller property if $T$ maps bounded continuous functions to bounded continuous functions.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Hopenhayn and Prescott, Stochastic monotonicity and stationary distributions for dynamic economies, Econometrica 60 (1992)](https://doi.org/10.2307/2951526)
- [Stachurski, Stochastic optimal growth with unbounded shock, Journal of Economic Theory 106 (2002)](https://doi.org/10.1006/jeth.2001.2842)
