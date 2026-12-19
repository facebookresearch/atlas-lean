# $\kappa$-variable mass-action system

Let $N$ be a [chemical reaction network](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md) on $n$ species, with reactions $y \to y'$ between complexes $y, y' \in \mathbb N^n$. A **$\kappa$-variable mass-action system** on $N$ is given by a rate-constant function $\kappa = (\kappa_{y \to y'})$ on $[0, \infty)$, piecewise differentiable and taking values in $(\eta, 1/\eta)$ for some $0 < \eta < 1$, through the rate functions

$$K_{y \to y'}(t, x) = \kappa_{y \to y'}(t)\, x^{y}, \qquad x^{y} = \prod_{i=1}^n x_i^{y_i} \quad (0^0 = 1);$$

its concentrations solve the nonautonomous system

$$\dot x(t) = \sum_{y \to y'}\kappa_{y \to y'}(t)\, x(t)^{y}\,(y' - y).$$

When $\kappa$ is constant in time this is the usual mass-action system with rate constants $\kappa_{y \to y'}$.

## Depends on

- [Chemical reaction network](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)

## Proof depends on

None.

## Sources

- C. Pantea, On the persistence and global stability of mass-action systems, SIAM J. Math. Anal. 44 (2012), 1636–1673. <https://arxiv.org/abs/1103.0603> Definition 2.6, equations (2.3) and (2.4).
