# Stochastic growth rate with dispersal

What is the long-run exponential growth rate of the total abundance of a population that disperses among $n$ randomly fluctuating patches? This page expresses that rate through the equilibrium patch distribution.

Let $\mathbf X_t = (X^1_t,\dots,X^n_t)^\top$, $t \ge 0$, be abundances in $n$ patches. Here $\mathbf X_0$ is the initial abundance vector at time $0$, and $^\top$ denotes the transpose. Let $\mu = (\mu_i)$ be the mean per-capita growth rates. Let $\Sigma = \Gamma^\top\Gamma$ be the environmental noise covariance, with $\Gamma$ an $n\times n$ matrix. Let $D$ be a dispersal matrix (nonnegative off-diagonal entries $D_{ij}$, the per-capita rate of moving from $i$ to $j$, and zero row sums):

$$d\mathbf X_t = \mathrm{diag}(\mathbf X_t)\big(\mu\,dt + \Gamma^\top d\mathbf B_t\big) + D^\top\mathbf X_t\,dt,$$

with $\mathbf B$ a vector of independent standard Brownian motions and $\mathrm{diag}(\mathbf y)$ the diagonal matrix whose diagonal is the vector $\mathbf y$.

Assume, as the source does, that $D$ is irreducible, which means it cannot be put into block upper-triangular form by relabeling the patches. Also assume that $\Sigma$ has full rank.

Let $S_t = \sum_i X^i_t$ be the total abundance, and let $\mathbf Y_t = \mathbf X_t/S_t$ be the patch distribution. Let $\mathbf Y_\infty$ be the random vector on the simplex $\Delta = \{\mathbf y\in\mathbb R^n : y_i \ge 0,\ \sum_i y_i = 1\}$ to which $\mathbf Y_t$ converges in law as $t\to\infty$ ([Equilibrium patch distribution under dispersal](equilibrium-patch-distribution-under-dispersal.md)). Here $\mathbb E$ denotes expectation, and $\log$ is the natural logarithm.

Without space ($n = 1$, with noise variance $\Sigma = \sigma^2$), the stochastic growth rate is $\mu - \sigma^2/2$.

**Theorem.** If $\mathbf X_0 \ne 0$, then almost surely

$$\chi := \lim_{t\to\infty}\frac1t\log S_t = \mu^\top\mathbb E[\mathbf Y_\infty] - \frac12\mathbb E\big[\mathbf Y_\infty^\top\Sigma\mathbf Y_\infty\big].$$

## Expansion

By Itô's formula, $d\log S_t = \big(\mu^\top\mathbf Y_t - \tfrac12\mathbf Y_t^\top\Sigma\mathbf Y_t\big)dt + \mathbf Y_t^\top\Gamma^\top d\mathbf B_t$. This holds because dispersal conserves total abundance and the noise of $S$ is the $\mathbf Y$-weighted noise.

The martingale term is $o(t)$, so $t^{-1}\log S_t$ is the time average of a function of $\mathbf Y$. The ergodicity of the patch-distribution diffusion (the dispersal term keeps it off the boundary) turns that average into the expectation under $\mathbf Y_\infty$.

## Depends on

- [Equilibrium patch distribution under dispersal](equilibrium-patch-distribution-under-dispersal.md)

## Proof depends on

- [Equilibrium patch distribution under dispersal](equilibrium-patch-distribution-under-dispersal.md)

## Sources

- Steven N. Evans, Peter L. Ralph, Sebastian J. Schreiber, Arnab Sen, "Stochastic population growth in spatially heterogeneous environments", arXiv (2011). Theorem 3.2 (Section 3). <https://doi.org/10.48550/arXiv.1105.2280>. Published version: Journal of Mathematical Biology 66(3) (2013), 423–476, <https://doi.org/10.1007/s00285-012-0514-0>; the locator refers to the arXiv version.
