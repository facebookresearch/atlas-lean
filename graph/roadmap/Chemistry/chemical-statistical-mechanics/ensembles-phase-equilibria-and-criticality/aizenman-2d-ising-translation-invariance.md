# Aizenman Translation Invariance of 2D Ising Gibbs States

Every infinite-volume Gibbs measure of the two-dimensional nearest-neighbour Ising ferromagnet at zero field is translation invariant, at every temperature, so stable interfaces between coexisting phases cannot exist in the plane.

Consider the Ising model on $\mathbb{Z}^2$ with energy $-J \sum_{\langle x y \rangle} \sigma_x \sigma_y$ over nearest-neighbour pairs, $J > 0$, zero external field and inverse temperature $\beta \ge 0$. A Gibbs measure is a probability measure $\mu$ on $\{-1, +1\}^{\mathbb{Z}^2}$ whose conditional distributions on every finite $\Lambda \subset \mathbb{Z}^2$, given the configuration outside $\Lambda$, are the finite-volume Boltzmann distributions. For $a \in \mathbb{Z}^2$ let $\theta_a$ be the shift $(\theta_a \sigma)_x = \sigma_{x + a}$. Then for every $\beta \ge 0$, every Gibbs measure $\mu$ and every $a \in \mathbb{Z}^2$,

$$
\mu \circ \theta_a^{-1} = \mu .
$$

## Context

The theorem shows that in two-dimensional systems, such as adsorbed monolayers and planar binary alloys, an interface between coexisting phases wanders so strongly that no Gibbs state can pin it, in contrast with the rigid interfaces of three-dimensional lattice systems at low temperature. It is the main step towards the complete classification of planar Ising Gibbs states as mixtures of the two pure phases.

## Depends on

None.

## Proof depends on

None.

## Expansion

Aizenman's proof works with an extremal Gibbs measure that is not translation invariant and studies the percolation of plus and minus clusters, using both nearest-neighbour and diagonal (star) connectivity, under this measure and under its reflections. Planar duality implies that a plus star-cluster crossing an annulus blocks minus nearest-neighbour crossings, and combining FKG with the symmetry between a measure and its spin-flipped, reflected image shows that a non-invariant state would require coexisting infinite plus and minus clusters, which the planar topology and the uniqueness of infinite clusters forbid. A comparison with the plus and minus states then shows that the measure agrees with its translates. Prerequisites are DLR Gibbs measures and extremal decomposition, FKG for the Ising model, planar duality between nearest-neighbour and star connectivity, and uniqueness of infinite clusters for translation-invariant measures with finite energy.

## Sources

- [M. Aizenman, Translation invariance and instability of phase coexistence in the two dimensional Ising system, Commun. Math. Phys. 73 (1980), 83-94](https://doi.org/10.1007/BF01942696)
