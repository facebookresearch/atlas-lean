# Persistence of weakly reversible systems with two-dimensional stoichiometric subspace

This node covers the following result. A $\kappa$-variable mass-action system on a reaction network is given by rate functions $K_{y \to y'}(t, x) = \kappa_{y \to y'}(t)\, x^{y}$, where the rate-constant function $\kappa$ is piecewise differentiable on $[0, \infty)$ and takes values in $(\eta, 1/\eta)$ for some $0 < \eta < 1$; the concentrations then solve $\dot x(t) = \sum_{y \to y'} \kappa_{y \to y'}(t)\, x(t)^{y} (y' - y)$. For a weakly reversible $\kappa$-variable mass-action system whose stoichiometric subspace is two-dimensional, every bounded trajectory $x(t)$ with positive initial condition $x(0) \in \mathbb{R}^n_{>0}$ is persistent: $\liminf_{t \to \infty} x_i(t) > 0$ for every species $i$.

## Remarks

With constant rate constants, $\kappa_{y \to y'}(t) = \kappa_{y \to y'} > 0$, this is the [persistence of weakly reversible mass-action systems with two-dimensional stoichiometric subspace](persistence-of-mass-action-systems/low-dimensional-persistence/persistent-of-finrank-two.md), its special case.

## Depends on

- [Chemical reaction network](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Weakly reversible reaction network](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)
- [Stoichiometric subspace](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)

## Expansion

A good expansion replaces this node by planned pages beside it, each citing the source below:

1. $\kappa$-variable mass-action systems for a [chemical reaction network](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md), with a piecewise differentiable rate-constant function taking values in $(\eta, 1/\eta)$.
2. [Weak reversibility](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md), the [stoichiometric subspace](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md) and its dimension.
3. Persistence of a bounded trajectory with positive initial condition, and the statement for two-dimensional stoichiometric subspaces.

Nothing beyond the statement above is claimed here.

## Sources

- C. Pantea, On the persistence and global stability of mass-action systems, SIAM J. Math. Anal. 44 (2012), 1636–1673. <https://arxiv.org/abs/1103.0603>
