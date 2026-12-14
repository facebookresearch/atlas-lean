# Choquet-integral representation of comonotonic monetary risk measures

Let $(\Omega,\mathcal{F},P)$ be a probability space, and let $\rho\colon L^\infty(\Omega,\mathcal{F},P)\to\mathbb{R}$ be a monetary risk measure (monotone with respect to the $P$-almost sure order, cash invariant and normalized by $\rho(0)=0$). Two random variables $X,Y\in L^\infty(\Omega,\mathcal{F},P)$ are **comonotone** if

$$
\bigl(X(\omega)-X(\omega')\bigr)\bigl(Y(\omega)-Y(\omega')\bigr)\ge 0\qquad\text{for }P\otimes P\text{-almost all }(\omega,\omega')\in\Omega\times\Omega;
$$

this does not depend on the choice of representatives. The risk measure $\rho$ is **comonotonic** if $\rho(X+Y)=\rho(X)+\rho(Y)$ whenever $X,Y\in L^\infty(\Omega,\mathcal{F},P)$ are comonotone. Define the normalized monotone set function (capacity) $c\colon\mathcal{F}\to[0,1]$ by $c(A)=\rho(-\mathbf{1}_A)$; because $\rho$ acts on $P$-equivalence classes, $c$ satisfies the null-set condition $c(A)=c(B)$ whenever $P(A\triangle B)=0$.

**Theorem (Schmeidler, 1986; Föllmer and Schied).** For every $X\in L^\infty(\Omega,\mathcal{F},P)$,

$$
\rho(X)=\int(-X)\,dc:=\int_{-\infty}^0\bigl(c(-X>t)-1\bigr)\,dt+\int_0^\infty c(-X>t)\,dt,
$$

the Choquet integral of the loss $-X$ with respect to $c$. Conversely, if $c\colon\mathcal{F}\to[0,1]$ is any monotone set function with $c(\emptyset)=0$, $c(\Omega)=1$ and $c(A)=c(B)$ whenever $P(A\triangle B)=0$, then the Choquet integral of $-X$ with respect to $c$ depends only on the $P$-equivalence class of $X$ and defines a comonotonic monetary risk measure on $L^\infty(\Omega,\mathcal{F},P)$.

## Depends on

- [Monetary and convex risk measures](monetary-and-convex-risk-measures.md)

## Proof route

Every bounded simple random variable $-X$ can be written as a finite linear combination of indicator functions of nested upper-level sets, which are pairwise comonotone, plus a constant. Comonotonic additivity, positive homogeneity (which follows from comonotonic additivity for rational multiples and monotonicity) and cash invariance identify $\rho(X)$ with the Choquet integral on simple functions. Approximation in $L^\infty(P)$ and Lipschitz continuity of both $\rho$ and the Choquet integral extend the identity to all $X\in L^\infty(\Omega,\mathcal{F},P)$. For the converse, the condition $c(A)=c(B)$ whenever $P(A\triangle B)=0$ makes $c(-X>t)$ invariant under modifying $X$ on a $P$-null set for every $t\in\mathbb{R}$, so the Choquet integral descends to $L^\infty(\Omega,\mathcal{F},P)$ and inherits monotonicity, cash invariance and comonotonic additivity from its properties on bounded measurable functions.

## Sources

- David Schmeidler, "Integral representation without additivity", *Proceedings of the American Mathematical Society* 97(2):255–260, 1986, [doi:10.1090/s0002-9939-1986-0835875-8](https://doi.org/10.1090/s0002-9939-1986-0835875-8), Proposition (p. 256, stated on bounded measurable functions).
- Hans Föllmer and Alexander Schied, *Stochastic Finance: An Introduction in Discrete Time*, 3rd revised and extended ed., de Gruyter, 2011, Section 4.7 (Comonotonic risk measures, pp. 228–235).
