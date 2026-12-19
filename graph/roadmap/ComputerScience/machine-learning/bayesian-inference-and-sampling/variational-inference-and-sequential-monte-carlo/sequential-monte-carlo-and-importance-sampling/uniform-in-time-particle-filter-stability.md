# Del Moral-Guionnet time-uniform stability of interacting particle filters

Under mixing conditions on the signal and bounded likelihood ratios, the nonlinear filter forgets its initial law exponentially fast, and interacting particle approximations have errors bounded uniformly in time.

**Theorem (Del Moral–Guionnet; Del Moral).** Let $\eta_{n+1}=\Phi_{n+1}(\eta_n)$ be a Feynman–Kac flow on a measurable space $E$, $\Phi_{n+1}(\eta)(dy)=\eta(G_nM_{n+1}(\cdot,dy))/\eta(G_n)$, with Markov kernels $M_n$ and positive bounded potentials $G_n$. Assume there are $\varepsilon\in(0,1]$ and $\delta\ge1$ with

$$
M_n(x,\cdot)\ge\varepsilon\,M_n(x',\cdot)\quad\text{for all }x,x',n,\qquad\sup_n\sup_{x,y}\frac{G_n(x)}{G_n(y)}\le\delta .
$$

1. (Stability) $\|\Phi_{p,n}(\mu)-\Phi_{p,n}(\nu)\|_{TV}\le C\rho^{\,n-p}\|\mu-\nu\|_{TV}$ for all $\mu,\nu$, with $\Phi_{p,n}=\Phi_n\circ\cdots\circ\Phi_{p+1}$ and constants $C<\infty$, $\rho\in[0,1)$ depending only on $\varepsilon$ and $\delta$.
2. (Uniform particle approximation) Let $\eta^N_0$ be the empirical measure of $N$ i.i.d. draws from $\eta_0$, and given $\eta^N_n$ let $\eta^N_{n+1}$ be the empirical measure of $N$ conditionally i.i.d. draws from $\Phi_{n+1}(\eta^N_n)$ (multinomial selection with weights $G_n$, then mutation by $M_{n+1}$). Then for every $p\ge1$ there is $c_p<\infty$ depending only on $p$, $\varepsilon$ and $\delta$ with

$$
\sup_{n\ge0}E\bigl[|\eta^N_n(f)-\eta_n(f)|^p\bigr]^{1/p}\le\frac{c_p\,\|f\|_\infty}{\sqrt N}\qquad\text{for all bounded }f\text{ and }N\ge1 .
$$

The bootstrap particle filter bound already in the graph is for a fixed time horizon, with constants that may grow with $n$; the point here is uniformity in time, which follows from the stability in part 1. The initialization must be i.i.d. from $\eta_0$: a deterministic, incorrect initial cloud already violates the bound at $n=0$.

## Expansion

For part 1, write $\Phi_{p,n}(\mu)(f)=\mu(G_{p,n}P_{p,n}f)/\mu(G_{p,n})$ with $G_{p,n}=Q_{p,n}1$ and the Markov kernels $P_{p,n}=Q_{p,n}(\cdot)/Q_{p,n}1$ built from the unnormalized semigroup $Q_{p,n}$. Show that the one-step mixing and the potential bound give $\sup G_{p,n}/\inf G_{p,n}\le\delta/\varepsilon$ and a Dobrushin coefficient $\beta(P_{p,n})\le(1-\varepsilon^2)^{n-p}$, and combine them through $\Phi_{p,n}(\mu)f-\Phi_{p,n}(\nu)f=(\mu-\nu)\bigl(G_{p,n}[P_{p,n}f-\Phi_{p,n}(\nu)f]\bigr)/\mu(G_{p,n})$. For part 2, telescope $\eta^N_n-\eta_n=\sum_{p\le n}[\Phi_{p,n}(\eta^N_p)-\Phi_{p,n}(\Phi_p(\eta^N_{p-1}))]$ (with $\Phi_0(\eta^N_{-1})=\eta_0$), bound each local sampling error in $L^p$ by Marcinkiewicz–Zygmund at order $N^{-1/2}$, propagate it with the same representation and the geometric contraction, and sum the geometric series.

## Depends on

- [Convergence of the bootstrap particle filter](../../../../../Probability/statistical-estimation/data-assimilation/bootstrap-particle-filter-convergence.md)
- [Bayesian filtering equations](../../../../../Probability/bayesian-statistics/bayesian-filtering-equations.md)

## Proof depends on

- [Convergence of the bootstrap particle filter](../../../../../Probability/statistical-estimation/data-assimilation/bootstrap-particle-filter-convergence.md)
- [Bayesian filtering equations](../../../../../Probability/bayesian-statistics/bayesian-filtering-equations.md)

## Sources

- P. Del Moral and A. Guionnet, *On the stability of interacting processes with applications to filtering and genetic algorithms*, Annales de l'Institut Henri Poincaré (B) Probability and Statistics 37(2) (2001), 155–194, <https://doi.org/10.1016/S0246-0203(00)01064-5>.
- P. Del Moral, *Feynman–Kac Formulae: Genealogical and Interacting Particle Systems with Applications*, Springer (2004), Chapters 4 and 7, <https://doi.org/10.1007/978-1-4684-9393-1>.
