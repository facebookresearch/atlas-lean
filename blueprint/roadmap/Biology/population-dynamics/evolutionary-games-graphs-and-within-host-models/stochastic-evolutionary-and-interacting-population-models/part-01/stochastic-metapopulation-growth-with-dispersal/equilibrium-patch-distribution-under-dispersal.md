# Equilibrium patch distribution under dispersal

How is a population spread over $n$ randomly fluctuating patches that are linked by dispersal? This page gives the dynamics of the vector of patch proportions and describes its behavior at large times.

Let $\mathbf X_t = (X^1_t,\dots,X^n_t)^\top$, $t \ge 0$, be abundances in $n$ patches. Here $\mathbf X_0$ is the initial abundance vector at time $0$, and $^\top$ denotes the transpose. Let $\mu = (\mu_i)$ be the mean per-capita growth rates. Let $\Sigma = \Gamma^\top\Gamma$ be the environmental noise covariance, with $\Gamma$ an $n\times n$ matrix. Let $D$ be a dispersal matrix (nonnegative off-diagonal entries $D_{ij}$, the per-capita rate of moving from $i$ to $j$, and zero row sums):

$$d\mathbf X_t = \mathrm{diag}(\mathbf X_t)\big(\mu\,dt + \Gamma^\top d\mathbf B_t\big) + D^\top\mathbf X_t\,dt,$$

with $\mathbf B$ a vector of independent standard Brownian motions and $\mathrm{diag}(\mathbf y)$ the diagonal matrix whose diagonal is the vector $\mathbf y$.

Assume, as the source does, that $D$ is irreducible, which means it cannot be put into block upper-triangular form by relabeling the patches. Also assume that $\Sigma$ has full rank. With $D = 0$, for instance, the occupation measure of $\mathbf Y$ need not converge almost surely.

Let $S_t = \sum_i X^i_t$, and let $\mathbf Y_t = \mathbf X_t/S_t$ be the patch distribution. The simplex is $\Delta = \{\mathbf y\in\mathbb R^n : y_i \ge 0 \text{ for all } i,\ \sum_i y_i = 1\}$. The empirical occupation measure of $\mathbf Y$ is $\Pi_t = \frac1t\int_0^t \delta_{\mathbf Y_s}\,ds$, where $\delta_{\mathbf y}$ is the point mass at $\mathbf y$.

The law of a random vector is its probability distribution, and $\mathbb E$ denotes expectation. $\mathbf Y_t$ converges in law to $\mathbf Y_\infty$ if $\mathbb E[h(\mathbf Y_t)] \to \mathbb E[h(\mathbf Y_\infty)]$ as $t\to\infty$ for every bounded continuous function $h$.

**Proposition.** If $\mathbf X_0 \ne 0$, then

$$d\mathbf Y_t = \big(\mathrm{diag}(\mathbf Y_t) - \mathbf Y_t\mathbf Y_t^\top\big)\Gamma^\top d\mathbf B_t + D^\top\mathbf Y_t\,dt + \big(\mathrm{diag}(\mathbf Y_t) - \mathbf Y_t\mathbf Y_t^\top\big)(\mu - \Sigma\mathbf Y_t)\,dt,$$

and $\mathbf Y_t$ converges in law to a random vector $\mathbf Y_\infty$ on the simplex, the empirical occupation measure of $\mathbf Y$ converging almost surely to its law.

## Expansion

The convergence comes from the ergodicity of the patch-distribution diffusion $\mathbf Y$, because the dispersal term keeps it off the boundary of the simplex.

## Depends on

None.

## Proof depends on

None.

## Sources

- Steven N. Evans, Peter L. Ralph, Sebastian J. Schreiber, Arnab Sen, "Stochastic population growth in spatially heterogeneous environments", arXiv (2011). Proposition 3.1 (Section 3). <https://doi.org/10.48550/arXiv.1105.2280>. Published version: Journal of Mathematical Biology 66(3) (2013), 423–476, <https://doi.org/10.1007/s00285-012-0514-0>; the locator refers to the arXiv version.
