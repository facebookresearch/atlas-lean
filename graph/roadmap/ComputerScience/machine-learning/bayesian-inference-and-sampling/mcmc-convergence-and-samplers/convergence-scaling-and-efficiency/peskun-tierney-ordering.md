# Peskun-Tierney ordering of asymptotic variances

Among Markov kernels reversible for the same target, a kernel that gives every measurable set, apart from the current point, at least as much probability (moving at least as often is not enough) gives ergodic averages with no larger asymptotic variance for every square-integrable function.

**Theorem (Peskun; Tierney).** Let $P_1,P_2$ be Markov kernels on a measurable space $\mathcal{X}$ with measurable singletons, both reversible with respect to a probability measure $\pi$, and suppose $P_1$ dominates $P_2$ off the diagonal:

$$
P_1(x,A\setminus\{x\})\ge P_2(x,A\setminus\{x\})\qquad\text{for all }x\in\mathcal{X}\text{ and measurable }A .
$$

For $f\in L^2(\pi)$ and a stationary chain $(X_k)$ with kernel $P$, let $v(f,P)=\lim_{n\to\infty}n^{-1}\operatorname{Var}\bigl(\sum_{k\le n}f(X_k)\bigr)\in[0,\infty]$. Then $v(f,P_1)\le v(f,P_2)$ for every $f\in L^2(\pi)$. In particular, among Metropolis–Hastings-type kernels with a common proposal, the acceptance function $\min\{1,r\}$ yields asymptotic variances no larger than any other acceptance function $a(r)$ satisfying detailed balance, such as Barker's $r/(1+r)$.

## Expansion

Show that off-diagonal domination implies $\mathcal{E}_{P_1}(f)\ge\mathcal{E}_{P_2}(f)$ for all $f\in L^2(\pi)$, where $\mathcal{E}_P(f)=\tfrac12\iint(f(y)-f(x))^2\pi(dx)P(x,dy)$: the integrand vanishes on the diagonal, and $P_1(x,\cdot)-P_2(x,\cdot)$ is a nonnegative measure off the diagonal. For $\bar f=f-\pi(f)$, express the asymptotic variance by the spectral theorem for the self-adjoint operator $P$ on mean-zero functions as $v(f,P)=\langle\bar f,(I+P)(I-P)^{-1}\bar f\rangle_\pi=2\langle\bar f,(I-P)^{-1}\bar f\rangle_\pi-\|\bar f\|_\pi^2$, with the value $\infty$ allowed. Since $I-P_1\ge I-P_2\ge0$ as quadratic forms, operator monotonicity of inversion (in the extended sense of Tierney) gives $\langle\bar f,(I-P_1)^{-1}\bar f\rangle\le\langle\bar f,(I-P_2)^{-1}\bar f\rangle$.

## Depends on

- [Metropolis–Hastings with densities is reversible](../../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)

## Proof depends on

- [Metropolis–Hastings with densities is reversible](../../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)

## Sources

- P. H. Peskun, *Optimum Monte-Carlo sampling using Markov chains*, Biometrika 60(3) (1973), 607–612, <https://doi.org/10.1093/biomet/60.3.607>.
- L. Tierney, *A note on Metropolis–Hastings kernels for general state spaces*, Annals of Applied Probability 8(1) (1998), 1–9, Theorem 4, <https://doi.org/10.1214/aoap/1027961031>.
