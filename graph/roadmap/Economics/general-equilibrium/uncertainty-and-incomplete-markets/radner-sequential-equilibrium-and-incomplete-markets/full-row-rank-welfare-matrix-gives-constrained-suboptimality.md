# Full row rank of the asset-transfer welfare matrix gives constrained suboptimality

If small transfers of assets from household $0$ to the other households are followed by spot market competitive equilibria along which the utilities are differentiable at the zero transfer, and the matrix of first-order utility effects of these transfers has full row rank, then some transfer makes every household strictly better off, so the competitive equilibrium allocation is constrained suboptimal.

Let the states, goods, households $h \in H = \{0, 1, \dots, H\}$, assets $a \in A = \{0, 1, \dots, A\}$, utility functions $W^h$, commodity allocations, portfolio allocations, spot market competitive equilibria and constrained suboptimality be those of the [Geanakoplos–Polemarchakis economy with numeraire assets](geanakoplos-polemarchakis-numeraire-asset-economy.md), and let $(q, p, y, x)$ be a competitive equilibrium of an economy $(e, W)$.

**Transfers.** A transfer is a vector $\theta = (\theta^{h'}_a)_{h' \in \{1, \dots, H\},\, a \in A} \in \mathbb{R}^{H(A+1)}$, where $\theta^{h'}_a$ is the amount of asset $a$ that household $0$ gives household $h'$; write $\theta^{h'} = (\theta^{h'}_a)_{a \in A} \in \mathbb{R}^{A+1}$. The transfer $\theta$ turns the portfolio allocation $y$ into $y(\theta)$, with

$$
y^0(\theta) = y^0 - \sum_{h'=1}^{H} \theta^{h'}, \qquad y^{h'}(\theta) = y^{h'} + \theta^{h'} \quad (h' = 1, \dots, H).
$$

Then $\sum_{h \in H} y^h(\theta) = \sum_{h \in H} y^h = 0$, so $y(\theta)$ is a portfolio allocation, and $y(0) = y$.

**Hypotheses.** Let $U \subseteq \mathbb{R}^{H(A+1)}$ be an open set containing $0$, and let $\theta \mapsto (p(\theta), x(\theta))$ be a map on $U$ with $(p(0), x(0)) = (p, x)$ such that, for every $\theta \in U$, $x(\theta) = (x^h(\theta))_{h \in H}$ is a commodity allocation and $(p(\theta), x(\theta))$ is a spot market competitive equilibrium for the portfolio allocation $y(\theta)$. Suppose that each $u_h(\theta) = W^h(x^h(\theta))$ is real-valued for $\theta \in U$, and that the map $u = (u_0, \dots, u_H) : U \to \mathbb{R}^{H+1}$ is [differentiable](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md) at $0$. Let $\mathcal{A}$ be the [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md) of $u$ at $0$: the real $(H+1) \times H(A+1)$ matrix whose entry in row $h$ and column $(h', a)$ is the partial derivative $\partial u_h / \partial \theta^{h'}_a$ at $0$.

**Lemma (Geanakoplos–Polemarchakis, Section 7).** If the [rank](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md) of $\mathcal{A}$ is $H + 1$, then there is a transfer $\theta \in U$ with

$$
W^h(x^h(\theta)) > W^h(x^h) \quad \text{for every } h \in H .
$$

In particular the allocation $(y, x)$ is constrained suboptimal, as the commodity allocation $x(\theta)$, the price vector $p(\theta)$ and the portfolio allocation $y(\theta)$ show.

Rank $H + 1$ needs at least $H + 1$ columns, that is $H(A + 1) \ge H + 1$, which holds exactly when $H \ge 1$ and $A \ge 1$: there are at least two households and at least two assets. When $H = 0$ the only transfer is the empty vector, $\mathcal{A}$ is a $1 \times 0$ matrix of rank $0$, and the hypothesis never holds.

The source works at a competitive equilibrium of a strongly regular economy, where the spot market competitive equilibrium is, locally, a continuously differentiable function of the portfolio allocation; it writes $a^{h'}$ for the transfer of asset $a$ to household $h'$ and $A$ for the matrix. The map $\theta \mapsto (p(\theta), x(\theta))$ and the differentiability of $u$ at $0$ are this page's hypotheses in place of that property.

## Depends on

- [Geanakoplos–Polemarchakis economy with numeraire assets](geanakoplos-polemarchakis-numeraire-asset-economy.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Fréchet differentiability at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)

## Proof depends on

- [The Jacobian matrix computes the derivative](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-mul-vec-eq-fderiv.md)
- [A linearly independent family of as many vectors as the dimension spans the space](../../../../LinearAlgebra/bases-and-dimension/span-eq-top-of-card-eq-finrank.md)

## Sources

- John D. Geanakoplos and Heraklis M. Polemarchakis, "Existence, regularity, and constrained suboptimality of competitive allocations when the asset market is incomplete", in *Uncertainty, Information, and Communication* (Essays in Honor of Kenneth J. Arrow, Vol. 3), Cambridge University Press, 1986, pp. 65–95, [doi:10.1017/CBO9780511983566.007](https://doi.org/10.1017/CBO9780511983566.007), reprinted as Cowles Foundation Paper 652; author's copy: <https://campuspress.yale.edu/johngeanakoplos/files/2017/07/10.-Existence-Regularity-and-Constrained-Suboptimality-of-Competitive-Allocations-when-the-Asset-1986-ww3e4s.pdf>. Section 7, pp. 84–85: the transfers $a^{h'}$ of asset $a$ from individual $0$ to individual $h'$, the matrix of derivatives of the utilities $W^h$ with respect to them, and the statement that full row rank of this matrix gives a change in the transfers that increases every $W^h$ (also the introduction, p. 69); strong regularity, Proposition 3, p. 82. The open set $U$, the map $\theta \mapsto (p(\theta), x(\theta))$, the differentiability hypothesis and the conclusion for a transfer in $U$ are this page's formulation.
