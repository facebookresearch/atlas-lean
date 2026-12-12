# Abbott-Farhi-Gutmann path-integral Green's function for dendritic trees

On a passive dendritic tree of arbitrary shape, the voltage response between two points equals a sum over all trips between them, each trip contributing the infinite-cable Green's function at its length times explicit reflection and transmission factors at branch points.

Let $T$ be a finite tree of passive cylindrical segments with characteristic conductances $g_k > 0$, on which $\partial_t V = \partial_x^2 V - V$ holds in electrotonic units, with continuity of $V$ and conservation of axial current at each node and sealed ($\partial_x V = 0$) or killed ($V = 0$) terminals. Let $G_\infty(L, t) = (4\pi t)^{-1/2} e^{-t - L^2/(4t)}$. For a source point $y$ in the interior of a segment $s_y$ and any $x \in T$, let $G_T(x, y, t)$ be the voltage at $x$ at time $t$ after a unit charge is injected at $y$ at time $0$, normalized so that it equals $G_\infty(|x - y|, t)$ when the tree is replaced by an infinite uniform cable identical to $s_y$.

**Theorem (Abbott, Farhi and Gutmann, 1991).** Under the hypotheses above, for points $x, y \in T$ and $t > 0$ the Green's function of the tree satisfies

$$
G_T(x, y, t) = \sum_{\text{trips } \gamma : y \to x} A_\gamma\, G_\infty\big(L_\gamma, t\big) ,
$$

where the sum is over trips $\gamma$ from $y$ to $x$ (paths along segments that may reverse direction at nodes and terminals), $L_\gamma$ is the electrotonic length of $\gamma$, and $A_\gamma$ is the product of the scattering factors met along $\gamma$: arriving at a node from segment $i$, a trip continuing into any other segment gets $2p_i$ and a trip reflected back into $i$ gets $2p_i - 1$, where $p_i = g_i / \sum_k g_k$ over the segments at that node; a sealed terminal gives $+1$ and a killed terminal $-1$. The series converges absolutely for every $t > 0$.

## Depends on

None.

## Proof depends on

- [At t > 0 the infinite-cable kernel solves the cable equation on ℝ](../../time-dependent-passive-cable-equation/infinite-green-cable.md)
- [Dominated convergence theorem for nonnegative functions](../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Cable equation on a tree and the node and terminal conditions.
2. Trip enumeration and the weight rules at branch points and terminals.
3. Absolute convergence of the trip sum and its identification with the Green's function.

## Sources

- [L. F. Abbott, E. Farhi and S. Gutmann, *The path integral for dendritic trees*, Biol. Cybern. 66 (1991), 49-60](https://doi.org/10.1007/BF00196452)
