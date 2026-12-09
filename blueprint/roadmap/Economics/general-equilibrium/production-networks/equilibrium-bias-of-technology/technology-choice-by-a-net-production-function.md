# Technology choice by a net production function

Fix sets $\mathcal Z \subseteq \mathbb{R}_+$ and $\mathcal L \subseteq \mathbb{R}^N_+$ of factor supplies and a convex set $\Theta \subseteq \mathbb{R}^K$ of technologies, and a *net production function* $F : \mathcal Z \times \mathcal L \times \Theta \to \mathbb{R}$, output net of the cost of technology, twice continuously differentiable in $(Z, \theta)$. The *equilibrium technology* at factor supplies $(\bar Z, \bar L) \in \mathcal Z \times \mathcal L$ is a choice $\theta^*(\bar Z, \bar L)$ of a maximizer of $\theta \mapsto F(\bar Z, \bar L, \theta)$ over $\Theta$, and the *price of factor $Z$* at technology $\theta$ is its marginal product $w_Z = \partial F / \partial Z$, evaluated at $(\bar Z, \bar L, \theta)$.

At factor supplies $(\bar Z, \bar L)$, when the partial derivatives $\partial \theta^*_j / \partial Z$ exist for $j = 1, \dots, K$:

- an increase in technology $\theta_j$ is *absolutely biased* toward $Z$ if $\partial w_Z / \partial \theta_j \ge 0$;
- there is *weak absolute equilibrium bias* if

    $$\sum_{j=1}^K \frac{\partial w_Z}{\partial \theta_j} \frac{\partial \theta^*_j}{\partial Z} \ge 0,$$

    the derivatives taken at $\theta = \theta^*(\bar Z, \bar L)$: the change in technology that an increase in the supply of $Z$ induces raises the price of $Z$;

- there is *strong absolute equilibrium bias* if the total derivative

    $$\frac{d w_Z}{dZ} = \frac{\partial w_Z}{\partial Z} + \sum_{j=1}^K \frac{\partial w_Z}{\partial \theta_j} \frac{\partial \theta^*_j}{\partial Z}$$

    of $Z \mapsto w_Z(Z, \bar L, \theta^*(Z, \bar L))$ at $\bar Z$ is positive: the induced change in technology outweighs the direct, diminishing-returns effect, so the price of a factor rises when its supply rises.

In the source's competitive Economy D, firms choose factors and a technology at given factor prices and $F$ is production net of the cost of technology; this page takes the equilibrium technology and the factor price in the reduced form above, which the source uses in its bias theorems.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Acemoglu, "Equilibrium bias of technology", *Econometrica* 75(5):1371–1409, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00797.x>: Section 2.1 (Economy D, the net production function (4), Assumption 1 and Proposition 1), Definitions 8, 9 and 12, Theorems 2 and 4 with their proofs, and Lemma 1 of the Appendix.
