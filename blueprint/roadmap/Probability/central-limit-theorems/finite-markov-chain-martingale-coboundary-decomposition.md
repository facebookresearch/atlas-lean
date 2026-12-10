# Bounded martingale–coboundary decomposition for a finite Markov chain

Let $(X_t)_{t\geq0}$ be a Markov chain on a finite nonempty set $S$, with stochastic transition matrix $P$ and any initial law. Let $\mathcal F_t=\sigma(X_0,\ldots,X_t)$, let $g:S\to\mathbb R$, and put $f=g-Pg$, where $(Pg)(x)=\sum_{y\in S}P(x,y)g(y)$. For $t\geq1$ and $n\geq0$ put

$$D_t=g(X_t)-(Pg)(X_{t-1}),\qquad M_n=\sum_{t=1}^n D_t,\qquad M_0=0.$$

Then $(M_n)$ is a martingale for $(\mathcal F_n)$, and

$$\sum_{t=0}^{n-1}f(X_t)=M_n+g(X_0)-g(X_n).$$

Writing $\|g\|_\infty=\max_{x\in S}|g(x)|$, both $|D_t|$ and $|g(X_0)-g(X_n)|$ are at most $2\|g\|_\infty$.

## Depends on

- [Finite-state Markov chain with a given transition matrix](../markov-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Martingales, submartingales and supermartingales](../martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Discrete Dynkin martingale for a bounded observable](../markov-chains/markov-and-strong-markov-properties/martingale-dynkin.md)

## Proof

Apply the discrete Dynkin martingale theorem to the observable $g$ and the natural filtration. Its compensated process is $g(X_n)-g(X_0)+\sum_{t=0}^{n-1}f(X_t)$. Its successive differences are precisely $D_t$, by the one-step identity $\mathbb E[g(X_t)\mid\mathcal F_{t-1}]=(Pg)(X_{t-1})$ and $f=g-Pg$. Summing the differences reproduces the compensated process, so rearranging gives the claimed decomposition. The increment bound holds because $(Pg)(x)$ is a convex combination of the values of $g$; the endpoint bound follows from the triangle inequality.

## Sources

- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, 2nd edition, Cambridge University Press (2009), Chapter 17 (martingale reduction via the Poisson equation).
- P. W. Glynn and A. Infanger, *Solving Poisson’s Equation: Existence, Uniqueness, Martingale Structure, and CLT*, [arXiv:2202.10404v1](https://arxiv.org/pdf/2202.10404), Introduction, equations (1.1)–(1.2), §2, Theorem 2 and equation (2.8), and §4, Remark 6 (the increment formula). The bounded estimates here are for the finite-state case.
