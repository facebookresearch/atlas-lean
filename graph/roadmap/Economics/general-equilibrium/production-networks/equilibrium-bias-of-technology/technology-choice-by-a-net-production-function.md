# Technology choice by a net production function

Fix sets $\mathcal Z \subseteq \mathbb{R}_+$ and $\mathcal L \subseteq \mathbb{R}^N_+$ of factor supplies and a convex set $\Theta \subseteq \mathbb{R}^K$ of technologies, with finite dimensions $N,K\in\mathbb N$. Coordinates are indexed by `Fin N` and `Fin K`, corresponding respectively to $1,\dots,N$ and $1,\dots,K$. Fix a _net production function_ $F : \mathcal Z \times \mathcal L \times \Theta \to \mathbb{R}$, output net of the cost of technology, together with an ambient extension to $\mathbb R\times\mathbb R^N\times\mathbb R^K$. For each feasible $L$, this extension is twice continuously differentiable in $(Z,\theta)$ in a neighborhood of every feasible $(Z,\theta)$. No differentiability in $L$ is required. All derivatives below are ordinary ambient derivatives of the fixed extensions, including at boundary points.

The _equilibrium technology_ at factor supplies $(\bar Z,\bar L)\in\mathcal Z\times\mathcal L$ is a feasible choice $\theta^*(\bar Z,\bar L)\in\Theta$ of a maximizer of $\theta\mapsto F(\bar Z,\bar L,\theta)$ over $\Theta$, and the _price of factor_ _$Z$_ at technology $\theta$ is its marginal product $w_Z=\partial F/\partial Z$, evaluated at $(\bar Z,\bar L,\theta)$. An equilibrium selection is an ambient function $\theta^*:\mathbb R\times\mathbb R^N\to\mathbb R^K$ whose value is an equilibrium technology at every feasible supply pair. No existence, uniqueness or differentiability of such a selection is asserted.

At factor supplies $(\bar Z,\bar L)$, for an equilibrium selection when the partial derivatives $\partial\theta^*_j/\partial Z$ exist for $j=1,\dots,K$:

- an increase in technology $\theta_j$, at any feasible technology $\theta$, is _absolutely biased_ toward $Z$ exactly when $\partial w_Z/\partial\theta_j\ge0$, with this partial derivative varying only coordinate $j$;
- there is _weak absolute equilibrium bias_ exactly when

$$\sum_{j=1}^K \frac{\partial w_Z}{\partial\theta_j}\frac{\partial\theta^*_j}{\partial Z}\ge0,$$

the derivatives taken at $\theta=\theta^*(\bar Z,\bar L)$: the change in technology that an increase in the supply of $Z$ induces raises the price of $Z$;

- there is _strong absolute equilibrium bias_ exactly when the actual total derivative

$$\frac{d w_Z}{dZ}=\frac{\partial w_Z}{\partial Z}+\sum_{j=1}^K\frac{\partial w_Z}{\partial\theta_j}\frac{\partial\theta^*_j}{\partial Z}$$

of $Z\mapsto w_Z(Z,\bar L,\theta^*(Z,\bar L))$ at $\bar Z$ exists with this chain-rule value and is strictly positive. No diminishing-returns hypothesis or nonnegative factor-price condition is imposed.

These inequalities define bias classifications, rather than universal conclusions about every net production function.

## Sources

- D. Acemoglu, "Equilibrium bias of technology", *Econometrica* 75(5):1371–1409, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00797.x>: Section 2.1 (Economy D, the net production function (4), Assumption 1 and Proposition 1), Definitions 8, 9 and 12, Theorems 2 and 4 with their proofs, and Lemma 1 of the Appendix.
