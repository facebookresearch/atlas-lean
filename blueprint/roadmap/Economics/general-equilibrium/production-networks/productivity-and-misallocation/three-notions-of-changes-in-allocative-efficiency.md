# Three notions of changes in allocative efficiency

In a [production network with markups](production-network-with-markups.md), write equilibrium output as $Y(A, \mu) = \mathcal Y(A, X(A, \mu))$. Here $\mathcal Y(A, X)$ is the output of an admissible allocation matrix $X$ (the shares of each producer's output used by each user), and $X(A, \mu)$ is the equilibrium allocation matrix. Let $Y^*(A) = Y(A, 1)$ be the efficient output. Assume all three functions are differentiable. For a change $(d\log A, d\log\mu)$, define three changes in allocative efficiency:

- *due to reallocation*: $\Delta_1 = \frac{\partial \log \mathcal Y}{\partial X}\, dX$, with

    $$dX = \frac{\partial X}{\partial \log A} d\log A + \frac{\partial X}{\partial \log \mu} d\log\mu;$$

- *due to changes in wedges*:

    $$\Delta_2 = \frac{\partial \log \mathcal Y}{\partial X}\,\frac{\partial X}{\partial \log \mu}\, d\log\mu;$$

- *relative to the frontier*: $\Delta_3 = d\log Y - d\log Y^*$.

**Theorem.** If only the markups change, $d\log A = 0$, then $\Delta_1 = \Delta_2 = \Delta_3 = d\log Y$.

**Proof.** With $d\log A = 0$, $dX = \frac{\partial X}{\partial \log \mu} d\log \mu$, so $\Delta_1 = \Delta_2$. By the chain rule,

$$d\log Y = \frac{\partial \log \mathcal Y}{\partial \log A} d\log A + \frac{\partial \log \mathcal Y}{\partial X} dX = \Delta_1.$$

Finally, $Y^*$ depends on $A$ only, so $d\log Y^* = 0$ and $\Delta_3 = d\log Y$. ∎

With productivity changes, the three notions generally differ.

## Depends on

- [Production network with markups](production-network-with-markups.md)

## Proof depends on

None.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Section 5.2 (three different notions of changes in allocative efficiency) and footnote 35. Locators are to NBER Working Paper 24007, revised October 2020, pages 35–36.
