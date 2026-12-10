# Central limit theorem for additive functionals of finite Markov chains

Let $(X_t)_{t\geq0}$ be a Markov chain on a finite nonempty set $S$, with irreducible stochastic transition matrix $P$, stationary probability vector $\pi$ and any initial law. For $h:S\to\mathbb R$ write $\pi(h)=\sum_{x\in S}\pi(x)h(x)$ and $(Ph)(x)=\sum_{y\in S}P(x,y)h(y)$. Let $f:S\to\mathbb R$ satisfy $\pi(f)=0$, and let $g$ be the unique solution of $(I-P)g=f$ with $\pi(g)=0$.

Then, as $n\to\infty$,

$$\frac{1}{\sqrt n}\sum_{t=0}^{n-1} f(X_t)\ \xrightarrow{\ d\ }\ \mathcal N(0,\sigma^2),
\qquad \sigma^2=\pi\big(g^2-(Pg)^2\big)\geq0.$$

The squares are pointwise and $\mathcal N(0,0)$ means the point mass at $0$. No aperiodicity is assumed.

## Depends on

- [Finite-state Markov chain with a given transition matrix](../markov-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Irreducible stochastic matrix](../markov-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Stationary probability vector](../markov-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [The centered Poisson equation for a finite irreducible Markov chain](centered-poisson-equation-for-finite-markov-chains.md)
- [Convergence in distribution](../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [Bounded martingale–coboundary decomposition for a finite Markov chain](finite-markov-chain-martingale-coboundary-decomposition.md)
- [Predictable variance for the finite-chain martingale decomposition](finite-markov-chain-predictable-variance.md)
- [Martingale central limit theorem for bounded increments](martingale-central-limit-theorem.md)

## Proof

The centered Poisson equation gives $f=g-Pg$. The coboundary decomposition expresses the sum as $M_n+g(X_0)-g(X_n)$, with $M_0=0$ and bounded martingale increments $D_t=g(X_t)-(Pg)(X_{t-1})$, $t\geq1$, for the natural filtration $\mathcal F_t=\sigma(X_0,\ldots,X_t)$. Its normalized predictable variance converges almost surely, hence in probability, to the nonnegative constant $\sigma^2$. The martingale central limit theorem yields $M_n/\sqrt n\xrightarrow{d}\mathcal N(0,\sigma^2)$, including the limit at $\sigma^2=0$.

The endpoint correction has absolute value at most $2\max_{x\in S}|g(x)|/\sqrt n$, which tends to zero. Slutsky’s theorem therefore transfers the limit to the normalized sum. In this uniformly bounded case the transfer is just a distribution-function squeeze: for large $n$ the correction has absolute value below $\varepsilon$, so the distribution function of the sum at $x$ lies between those of $M_n/\sqrt n$ at $x-\varepsilon$ and $x+\varepsilon$. Let $\varepsilon$ decrease to zero through values at which both arguments are continuity points of the limit distribution. This works at every continuity point $x$ even for the point mass at $0$.

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd edition, Cambridge University Press (2009), Chapter 17 (central limit theorem via the Poisson equation).
- P. Hall and C. C. Heyde, *Martingale Limit Theory and Its Application*, Academic Press (1980), Chapter 3 (martingale central limit theorem).
- P. W. Glynn and A. Infanger, *Solving Poisson’s Equation: Existence, Uniqueness, Martingale Structure, and CLT*, [arXiv:2202.10404v1](https://arxiv.org/pdf/2202.10404), §4, equations (4.2)–(4.3) and Theorem 7, including its equivalent variance in equation (4.7). The proof above is for finite irreducible chains and uses occupation averages, not convergence of the one-time laws.
