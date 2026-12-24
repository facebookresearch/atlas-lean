# Selection density on neutral path space without stochastic integrals

For $x\in[0,1]$, let $X$ be the [continuous neutral Wright–Fisher process](modified-process.md) without mutation started at $x$, under the [path measure](raw-measure.md) $P_x$ and with its [natural filtration](../neutral-wright-fisher-martingale-problem/natural-filtration.md) $(\mathcal F_t)_{t\ge 0}$. For $\alpha\in\mathbb R$ and $t\ge 0$, evaluate the [genic selection weight](genic-selection-path-weight.md) on each path:

$$Z^\alpha_t = W^\alpha_t(X) = \exp\!\left(\alpha(X_t-X_0) - \frac{\alpha^2}{2}\int_0^t X_s(1-X_s)\,ds\right).$$

Then $Z^\alpha$ is a positive $(\mathcal F_t)$-martingale under $P_x$, with $\mathbb E_{P_x} Z^\alpha_t=1$ for every $t\ge 0$. Moreover $0<Z^\alpha_t\le e^{|\alpha|}$ for every $t\ge 0$, and $Z^0\equiv 1$.

## Depends on

- [Genic selection weight of a frequency path](genic-selection-path-weight.md)
- [Continuous modified Wright–Fisher process](modified-process.md)
- [Canonical path measure of the raw Wright–Fisher process](raw-measure.md)
- [Natural filtration of the realization](../neutral-wright-fisher-martingale-problem/natural-filtration.md)

## Proof depends on

- [Backward generator of the Wright–Fisher diffusion with selection](../wright-fisher-diffusion/generator.md)
- [The neutral realization solves the martingale problem](../neutral-wright-fisher-martingale-problem/is-wright-fisher-solution-zero-modified.md)
- [Derivative of the exponential of a linear function](../wright-fisher-diffusion/has-deriv-at-exp-mul.md)
- [Exponential martingale of a positive test function](../../../../../Probability/markov-chains/martingale-problems/exponential-martingale-for-positive-test-functio.md)
- [Continuous modification selected by Kolmogorov's theorem](continuous-realization-2.md)

## Sources

- J. G. Schraiber, [*A path integral formulation of the Wright–Fisher process with genic selection*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3932315/#FD6), *Theoretical Population Biology* 92 (2014), 30–35, §2.2, equation (3) in the author manuscript, for the path weight only. That passage motivates the formula by comparing short-time transition densities, not by the martingale-problem argument.
- ATLAS, [the martingale problem for the neutral realization](../neutral-wright-fisher-martingale-problem/is-wright-fisher-solution-zero-modified.md) (`isWrightFisherSolution_zero_modifiedProcess`) and [the derivative of the exponential test](../wright-fisher-diffusion/has-deriv-at-exp-mul.md) (`hasDerivAt_exp_mul`), for the process and differentiation inputs respectively.
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 4 (change of measure), <https://doi.org/10.1002/9780470316658>
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991, Girsanov's theorem, <https://doi.org/10.1007/978-1-4612-0949-2> (background)
