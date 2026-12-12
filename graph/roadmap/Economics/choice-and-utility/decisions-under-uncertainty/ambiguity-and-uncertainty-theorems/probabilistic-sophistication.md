# Probabilistic sophistication

A preference over Savage acts is probabilistically sophisticated when the decision maker holds a subjective probability and ranks acts only through the outcome distributions they induce, monotonically in first-order stochastic dominance, without requiring expected utility.

**Setting.** Let $S$ be a state space with an algebra $\Sigma$ of events, $X$ a set of outcomes, and $\mathcal{F}$ the set of simple $\Sigma$-measurable acts $f:S\to X$. Let $\succsim$ be a weak order on $\mathcal{F}$, inducing a weak order on $X$ through constant acts. For a finitely additive probability $\mu$ on $\Sigma$, the act $f$ induces the simple distribution $P_{f,\mu}=\mu\circ f^{-1}$ on $X$. Let $\mathcal{D}(X)$ be the set of simple distributions on $X$.

**Definition (Probabilistic sophistication).** The preference $\succsim$ is probabilistically sophisticated if there are a finitely additive probability $\mu$ on $\Sigma$ and a function $V:\mathcal{D}(X)\to\mathbb{R}$ such that

$$
f\succsim g\iff V(P_{f,\mu})\ge V(P_{g,\mu}),
$$

where $V$ is monotone with respect to first-order stochastic dominance: if $P(\{y:y\succsim x\})\ge Q(\{y:y\succsim x\})$ for every $x\in X$, then $V(P)\ge V(Q)$, strictly if some inequality is strict.

**Conventions.** Subjective expected utility is the special case $V(P)=\int u\,dP$. Acts inducing the same distribution under $\mu$ are indifferent. In the Machina–Schmeidler setting $\mu$ is convex-ranged and $V$ is mixture continuous.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Machina and Schmeidler (1992), A More Robust Definition of Subjective Probability, Econometrica 60](https://doi.org/10.2307/2951565)
