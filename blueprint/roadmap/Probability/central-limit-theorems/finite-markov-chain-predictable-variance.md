# Predictable variance for the finite-chain martingale decomposition

Let $(X_t)_{t\geq0}$ be a finite irreducible Markov chain with transition matrix $P$ on a nonempty state set $S$, stationary probability vector $\pi$, and any initial law. Write $\pi(h)=\sum_{x\in S}\pi(x)h(x)$. For any $g:S\to\mathbb R$, use $\mathcal F_t=\sigma(X_0,\ldots,X_t)$ and $D_t=g(X_t)-(Pg)(X_{t-1})$ for $t\geq1$. With products and powers taken pointwise, define

$$v(x)=\big(P(g^2)\big)(x)-\big((Pg)(x)\big)^2.$$

The function $v$ is bounded and nonnegative, and $\mathbb E[D_t^2\mid\mathcal F_{t-1}]=v(X_{t-1})$ almost surely. The normalized predictable variance satisfies

$$\frac1n\sum_{t=1}^n \mathbb E[D_t^2\mid\mathcal F_{t-1}]
   \longrightarrow \pi(v)=\pi\big(g^2-(Pg)^2\big)\qquad\text{almost surely}.$$

## Depends on

- [Finite-state Markov chain with a given transition matrix](../markov-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Irreducible stochastic matrix](../markov-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Stationary probability vector](../markov-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [Conditional expectation given a σ-field](../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Bounded martingale–coboundary decomposition for a finite Markov chain](finite-markov-chain-martingale-coboundary-decomposition.md)
- [Occupation strong law for a finite irreducible Markov chain](../markov-chains/convergence-theorem-for-finite-markov-chains/occupation-strong-law-for-a-finite-irreducible-markov-chain.md)

## Proof

The increments have conditional mean zero by the martingale decomposition. The conditional second moment is the variance of the values $g(y)$ with weights $P(X_{t-1},y)$. More explicitly, the one-step Markov property applied to $g^2$ gives the first term in $v(X_{t-1})$, while subtracting the square of the conditional mean of $g(X_t)$ gives the second. Equivalently,

$$v(x)=\sum_{y\in S} P(x,y)\big(g(y)-(Pg)(x)\big)^2.$$

Thus $0\leq v(x)\leq (P(g^2))(x)\leq \max_{y\in S}|g(y)|^2$. Taking the countable intersection of the conditional moment identities and applying the occupation strong law to $v$ gives the almost-sure limit from any initial law (the sample times are $0,\ldots,n-1$). Finally $\pi P=\pi$ gives $\pi(P(g^2))=\pi(g^2)$. None of these steps requires aperiodicity.

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd edition, Cambridge University Press (2009), Chapter 17 (the Poisson-equation approach to the central limit theorem).
- P. Hall and C. C. Heyde, *Martingale Limit Theory and Its Application*, Academic Press (1980), Chapter 3 (predictable variance in the martingale central limit theorem).
- P. W. Glynn and A. Infanger, *Solving Poisson’s Equation: Existence, Uniqueness, Martingale Structure, and CLT*, [arXiv:2202.10404v1](https://arxiv.org/pdf/2202.10404), §4, Theorem 7, equation (4.7) and Remark 6. With $f=g-Pg$, the expression $2\pi(gf)-\pi(f^2)$ of (4.7) equals $\pi(g^2-(Pg)^2)$; the almost-sure variance convergence above uses the finite-chain occupation law.
