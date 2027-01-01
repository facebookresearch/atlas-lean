# Convergence of slice sampler Markov chains

The simple slice sampler is uniformly ergodic for bounded densities with bounded support and geometrically ergodic under a regularity condition on the volumes of level sets, with density-independent bounds for log-concave targets.

**Theorem (Roberts–Rosenthal; Mira–Tierney).** Let $f:\mathbb{R}^d\to[0,\infty)$ be integrable with $\int f>0$, and let the simple slice sampler update a point $x$ with $0<f(x)\le\operatorname{ess\,sup}f$ by drawing $y\sim\mathrm{Unif}(0,f(x))$ and then $x'\sim\mathrm{Unif}(\{z:f(z)>y\})$. Let $Q(y)=\operatorname{Leb}\{z:f(z)>y\}$. Then the $x$-chain is reversible with respect to the density proportional to $f$, and:

1. If $f$ is bounded and has bounded support, the chain is uniformly ergodic.
2. If $f$ is bounded and $y\mapsto yQ'(y)$ is nonincreasing on a neighbourhood of $0$ (with $Q$ differentiable there), the chain is geometrically ergodic.
3. If $f$ is log-concave, explicit total-variation bounds hold that depend only on the dimension and the starting level $f(x_0)/\sup f$, not on the particular density.

## Expansion

Show that the $x$-chain is the $x$-marginal of a two-block Gibbs sampler on the region under the graph of $f$, which gives reversibility. Reduce the chain to the one-dimensional chain of levels $f(x_k)$, whose kernel depends only on $Q$. For uniform ergodicity, prove a whole-space minorization from boundedness of $f$ and its support. For geometric ergodicity, construct a drift function in the level variable using monotonicity of $yQ'(y)$; for log-concave $f$, use Brunn–Minkowski to control $Q$ and obtain explicit bounds.

## Depends on

- [Gibbs sampling leaves the target stationary](../../markov-chain-monte-carlo/invariant-gibbs-kernel.md)

## Proof depends on

- [Gibbs sampling leaves the target stationary](../../markov-chain-monte-carlo/invariant-gibbs-kernel.md)
- [Meyn–Tweedie geometric ergodicity theorem](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/meyn-tweedie-geometric-ergodicity.md)
- [Geometric Foster–Lyapunov drift condition](../../../../../Probability/markov-chains/foster-lyapunov-criteria/quantitative-mcmc-and-couplings/harris-ergodicity-and-conductance/foster-lyapunov-geometric-drift-condition.md)

## Sources

- G. O. Roberts and J. S. Rosenthal, *Convergence of slice sampler Markov chains*, Journal of the Royal Statistical Society Series B 61(3) (1999), 643–660, <https://doi.org/10.1111/1467-9868.00198>.
- A. Mira and L. Tierney, *Efficiency and convergence properties of slice samplers*, Scandinavian Journal of Statistics 29(1) (2002), 1–12, <https://doi.org/10.1111/1467-9469.00267>.
