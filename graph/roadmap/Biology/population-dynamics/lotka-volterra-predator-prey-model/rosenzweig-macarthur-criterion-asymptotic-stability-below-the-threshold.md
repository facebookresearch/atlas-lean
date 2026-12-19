# Rosenzweig–MacArthur criterion: the coexistence equilibrium is asymptotically stable below the threshold

When the predator and prey isoclines of the Rosenzweig–MacArthur model meet to the right of the hump of the prey isocline, the coexistence equilibrium is locally asymptotically stable.

Consider the [Rosenzweig–MacArthur model](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/field.md) $S' = \gamma S(1 - S/K) - (m/y)\, xS/(a + S)$, $x' = x\bigl(mS/(a + S) - D_0\bigr)$ with [positive parameters](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/params.md) and $m > D_0$, its [break-even prey density](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/lam.md) $\lambda = a/(m/D_0 - 1)$ and its [coexistence equilibrium](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/coexistence-eq.md) $(\lambda, x^*)$. If $\lambda < K < a + 2\lambda$, then $(\lambda, x^*)$ is locally asymptotically stable: it is Lyapunov stable, and every [solution](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/is-solution.md) starting close enough to it converges to it.

For $K > a + 2\lambda$ the equilibrium is [unstable](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/unique-limit-cycle.md).

## Depends on

- [Rosenzweig–MacArthur vector field](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/field.md)
- [Rosenzweig–MacArthur parameters](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/params.md)
- [Break-even prey density](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/lam.md)
- [Coexistence equilibrium](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/coexistence-eq.md)
- [Solution of the model](../evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/rosenzweig-mac-arthur/is-solution.md)

## Proof depends on

None.

## Sources

- S. B. Hsu, On global stability of a predator–prey system, Math. Biosci. 39 (1978), 1–10, <https://doi.org/10.1016/0025-5564(78)90025-1>, Section 2: "the stability conditions can be stated graphically as follows: if the prey isocline y = xg(x)/p(x) is decreasing (increasing) at x*, then (x*,y*) is asymptotically stable (unstable). That is precisely the stability criterion of Rosenzweig and MacArthur [14]", and, for this model, "(x*,y*) is asymptotically stable if x* < K < a+2x*".
- Original result: M. L. Rosenzweig and R. H. MacArthur, Graphical representation and stability conditions of predator–prey interactions, Am. Nat. 97 (1963), 209–223, <https://doi.org/10.1086/282272>, as cited by Hsu.
