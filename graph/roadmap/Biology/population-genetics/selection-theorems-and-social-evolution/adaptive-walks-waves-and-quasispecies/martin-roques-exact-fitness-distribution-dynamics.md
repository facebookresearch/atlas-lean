# Martin–Roques non-stationary dynamics of fitness distributions

For an asexual population in Fisher's geometric model with Gaussian mutation, the fitness distribution obeys a replicator–mutator equation that Martin and Roques solved exactly; from a clonal start, mean fitness first falls as mutational variance builds up and then, if the start is far enough from the optimum, rises toward equilibrium.

Let an infinite asexual population have phenotypes in $\mathbb{R}^n$ with Malthusian fitness $m(z) = r_{\max} - \|z\|^2/2$, let mutation occur at rate $U$ with Gaussian effects $N(0, \lambda I_n)$, and in the diffusion approximation let the phenotype density solve $\partial_tq = \mu\Delta q + (m - \bar m(t))q$ with $\mu = U\lambda/2$, starting from a clone at $z_0$.

**Theorem (Martin and Roques, 2016).** Under the hypotheses above, a Gaussian ansatz reduces the equation to the Riccati equation $v' = 2\mu - v^2$, $v(0) = 0$, for the per-trait variance and a linear equation for the mean, whose unique solutions give variance $\sqrt{2\mu}\tanh(\sqrt{2\mu}t)$ and mean $z_0/\cosh(\sqrt{2\mu}t)$, so

$$
\bar m(t) = r_{\max} - \frac{n\sqrt{2\mu}}{2}\tanh\big(\sqrt{2\mu}\,t\big) - \frac{\|z_0\|^2}{2\cosh^2\big(\sqrt{2\mu}\,t\big)},
$$

which tends to $r_{\max} - n\sqrt{2\mu}/2$; $\bar m$ decreases monotonically if $\|z_0\|^2 \le n\sqrt{2\mu}/2$ and otherwise decreases to a single minimum and then increases. Standing variation and epistasis enter through the initial cumulant generating function in the general solution.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Replicator–mutator equation and its diffusion approximation.
2. Gaussian ansatz and the Riccati and linear equations for variance and mean.
3. Mean fitness trajectory and its monotonicity regimes.

## Sources

- [G. Martin and L. Roques, *The nonstationary dynamics of fitness distributions: asexual model with epistasis and standing variation*, Genetics 204 (2016), 1541–1558](https://doi.org/10.1534/genetics.116.187385)
