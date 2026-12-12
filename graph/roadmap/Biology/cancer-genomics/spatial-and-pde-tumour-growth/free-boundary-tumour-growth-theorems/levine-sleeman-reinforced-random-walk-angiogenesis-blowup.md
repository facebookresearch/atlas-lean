# Levine-Sleeman theorem on blow-up and collapse in reinforced random walk models of capillary formation

Reinforced random walk models of capillary formation, $p_t = D(p(\log(p/\tau(w)))_x)_x$ with $w_t = \lambda pw$, can be transformed to linear problems whose exact solutions blow up in finite time or collapse, modelling capillary sprouting.

Let $D, \lambda > 0$ and consider on an interval with no-flux boundary conditions $p_t = D\left( p\left( \log\frac{p}{\tau(w)} \right)_x \right)_x$, $w_t = \lambda pw$, for endothelial cell density $p > 0$ and protease or control species $w > 0$, with a positive smooth sensitivity $\tau$ (for instance $\tau(w) = w^\gamma$ or the forms in the source).

**Theorem (Levine–Sleeman 1997).** Under the hypotheses above, for the classes of $\tau$ treated in the source, a change of variables reduces the system to a linear (or Liouville-type) equation, and explicit solutions exist for which $p$ blows up in finite time $T^*$ at an interior point, while for other parameter ranges $p$ collapses to zero locally; along all smooth solutions

$$
\frac{d}{dt}\int p\,dx = 0, \qquad \limsup_{t \nearrow T^*} \lVert p(t) \rVert_{L^\infty} = \infty \ \text{(blow-up solutions)} .
$$

Blow-up of the cell density is interpreted as the aggregation of endothelial cells initiating a capillary sprout.

## Depends on

None.

## Proof depends on

- [Fundamental solution of the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/heat-kernel.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reinforced random walk continuum model for angiogenesis
2. Transformations to solvable linear problems
3. Exact blow-up and collapse solutions and their parameter dependence

## Sources

- [H. A. Levine and B. D. Sleeman, *A System of Reaction Diffusion Equations Arising in the Theory of Reinforced Random Walks*, SIAM J. Appl. Math. 57 (1997), 683-730](https://doi.org/10.1137/S0036139995291106)
