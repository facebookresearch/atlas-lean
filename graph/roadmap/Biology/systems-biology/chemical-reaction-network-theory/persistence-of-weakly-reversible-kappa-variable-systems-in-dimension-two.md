# Persistence of weakly reversible systems with two-dimensional stoichiometric subspace

Let $N$ be a [weakly reversible](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md) reaction network on $n$ species whose [stoichiometric subspace](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md) is two-dimensional, and consider a [$\kappa$-variable mass-action system](kappa-variable-mass-action-system.md) on $N$. Then every bounded trajectory $x(t)$, $t \ge 0$, with positive initial condition $x(0) \in \mathbb R^n_{>0}$ is persistent:

$$\liminf_{t \to \infty} x_i(t) > 0 \qquad \text{for every species } i.$$

## Remarks

With constant rate constants, $\kappa_{y \to y'}(t) = \kappa_{y \to y'} > 0$, this is the [persistence of weakly reversible mass-action systems with two-dimensional stoichiometric subspace](persistence-of-mass-action-systems/low-dimensional-persistence/persistent-of-finrank-two.md), its special case.

## Depends on

- [$\kappa$-variable mass-action system](kappa-variable-mass-action-system.md)
- [Weakly reversible reaction network](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)
- [Stoichiometric subspace](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)

## Proof depends on

None.

## Sources

- C. Pantea, On the persistence and global stability of mass-action systems, SIAM J. Math. Anal. 44 (2012), 1636–1673. <https://arxiv.org/abs/1103.0603> Corollary 5.1 (any bounded trajectory of a weakly reversible $\kappa$-variable mass-action system with two-dimensional stoichiometric subspace is persistent), which follows Theorem 5.1 (in any $\kappa$-variable mass-action system with two-dimensional stoichiometric subspace and lower-endotactic stoichiometric subnetworks, all bounded trajectories are persistent), with Definition 2.8 (stoichiometric subnetworks are unions of connected components of the reaction graph, hence weakly reversible when $N$ is), Remark 3.4 (a weakly reversible network is endotactic, in particular lower-endotactic) and Definition 2.12 (persistence of a trajectory with positive initial condition).
