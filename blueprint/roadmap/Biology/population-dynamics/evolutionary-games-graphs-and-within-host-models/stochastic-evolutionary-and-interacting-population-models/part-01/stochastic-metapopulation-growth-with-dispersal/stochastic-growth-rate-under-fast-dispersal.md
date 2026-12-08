# Stochastic growth rate under fast dispersal

What happens to the patch distribution and the stochastic growth rate of a population in randomly fluctuating patches when all its dispersal rates are scaled up without bound? This page gives the fast-dispersal limit.

Let $\mathbf X_t = (X^1_t,\dots,X^n_t)^\top$, $t \ge 0$, be abundances in $n$ patches, with $^\top$ the transpose. Let $\mu = (\mu_i)$ be the mean per-capita growth rates. Let $\Sigma = \Gamma^\top\Gamma$ be the environmental noise covariance, with entries $\sigma_{ij}$ and $\Gamma$ an $n\times n$ matrix of full rank. Let $D$ be a dispersal matrix (nonnegative off-diagonal entries $D_{ij}$, the per-capita rate of moving from $i$ to $j$, and zero row sums):

$$d\mathbf X_t = \mathrm{diag}(\mathbf X_t)\big(\mu\,dt + \Gamma^\top d\mathbf B_t\big) + D^\top\mathbf X_t\,dt,$$

with $\mathbf B$ a vector of independent standard Brownian motions and $\mathrm{diag}(\mathbf y)$ the diagonal matrix whose diagonal is the vector $\mathbf y$.

Let $S_t = \sum_i X^i_t$, and let $\mathbf Y_t = \mathbf X_t/S_t$ be the patch distribution. The simplex is $\Delta = \{\mathbf y\in\mathbb R^n : y_i \ge 0,\ \sum_i y_i = 1\}$, and its interior is the set of its points with all $y_i > 0$.

A dispersal matrix $Q$ is irreducible if it cannot be put into block upper-triangular form by relabeling the patches. Its stationary distribution is the vector $\pi \in \Delta$ with $\pi^\top Q = 0$. For $D = \delta Q$ with $\delta > 0$, let $\mathbf Y_\infty(\delta)$ be the equilibrium patch distribution. This is the random vector on $\Delta$ to which $\mathbf Y_t$ converges in law ([Equilibrium patch distribution under dispersal](equilibrium-patch-distribution-under-dispersal.md)). Let $\chi(\delta) = \lim_{t\to\infty} t^{-1}\log S_t$ be the stochastic growth rate ([Stochastic growth rate with dispersal](stochastic-growth-rate-with-dispersal.md)).

**Proposition.** If $D = \delta Q$ with $Q$ an irreducible dispersal matrix with stationary distribution $\pi$ in the interior of the simplex, then as $\delta \to \infty$, $\mathbf Y_\infty(\delta) \to \pi$ in law and

$$\chi(\delta) \to \mu^\top\pi - \frac12\pi^\top\Sigma\pi.$$

Without space, the variance penalty is $\sigma^2/2$, where $\sigma^2$ is the noise variance. Spreading over patches with imperfectly correlated noise lowers this penalty to $\pi^\top\Sigma\pi/2$. So dispersal can turn every locally declining population ($\mu_i - \sigma_{ii}/2 < 0$ for all $i$) into a persistent one.

## Expansion

With fast irreducible dispersal, $\mathbf Y$ is pinned near the stationary law $\pi$ of $Q$.

## Depends on

- [Equilibrium patch distribution under dispersal](equilibrium-patch-distribution-under-dispersal.md)
- [Stochastic growth rate with dispersal](stochastic-growth-rate-with-dispersal.md)

## Proof depends on

- [Equilibrium patch distribution under dispersal](equilibrium-patch-distribution-under-dispersal.md)
- [Stochastic growth rate with dispersal](stochastic-growth-rate-with-dispersal.md)

## Sources

- Steven N. Evans, Peter L. Ralph, Sebastian J. Schreiber, Arnab Sen, "Stochastic population growth in spatially heterogeneous environments", arXiv (2011). Proposition 4.1 (Section 4). <https://doi.org/10.48550/arXiv.1105.2280>. Published version: Journal of Mathematical Biology 66(3) (2013), 423–476, <https://doi.org/10.1007/s00285-012-0514-0>; the locator refers to the arXiv version.
