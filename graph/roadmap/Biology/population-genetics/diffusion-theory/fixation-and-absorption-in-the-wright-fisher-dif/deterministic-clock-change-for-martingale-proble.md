# Deterministic clock change for martingale problems

Let $\nu : [0, \infty) \to (0, \infty)$ be continuous and $\Lambda(t) = \int_0^t \nu(s)^{-1}\, ds$, a strictly increasing $C^1$ function with $\Lambda(0) = 0$, and let $L_0 f(x) = \tfrac12 x(1 - x) f''(x)$.

1. If $Y$ solves the martingale problem for $L_0$ with respect to a filtration $(\mathcal G_r)$, then $X_t = Y_{\Lambda(t)}$ solves the [time-inhomogeneous martingale problem](time-inhomogeneous-martingale-problem.md) for $A_t = \nu(t)^{-1} L_0$ with respect to $\mathcal F_t = \mathcal G_{\Lambda(t)}$.
2. Conversely, if $X$ solves the time-inhomogeneous martingale problem for $(A_t)$ with respect to $(\mathcal F_t)$, then $Y_r = X_{\Lambda^{-1}(r)}$ solves the martingale problem for $L_0$ on $[0, \Lambda(\infty))$ with respect to $\mathcal G_r = \mathcal F_{\Lambda^{-1}(r)}$.

Both follow from the substitution $r = \Lambda(s)$, $dr = \nu(s)^{-1}\, ds$, in the compensator: $\int_0^t \nu(s)^{-1} L_0 f(Y_{\Lambda(s)})\, ds = \int_0^{\Lambda(t)} L_0 f(Y_r)\, dr$.

## Depends on

- [Time-inhomogeneous martingale problem](time-inhomogeneous-martingale-problem.md)
- [Filtrations and progressive measurability](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Martingale problem for the Wright–Fisher diffusion](is-wright-fisher-solution.md)
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Change of variables on an injective differentiable image](../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md)
- [Martingales indexed by a preordered set](../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 6 (random time changes, deterministic case), <https://doi.org/10.1002/9780470316658>
- S. P. Otto and M. C. Whitlock, "The probability of fixation in populations of changing size", *Genetics* 146(2) (1997), 723–733, <https://doi.org/10.1093/genetics/146.2.723>, also at <https://pmc.ncbi.nlm.nih.gov/articles/PMC1208011/> (background)
