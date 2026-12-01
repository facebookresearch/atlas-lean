
# A single-index representation exists exactly when the technology matrix has rank at most one

For the [bilinear flow surplus](bilinear-flow-surplus-with-multidimensional-types.md) $\xi(x, y) = (x + a)^\top Q\,(y - b)$ on $\mathcal X \times \mathcal Y$, where $Q$ is a real $X \times Y$ matrix and $\mathcal X$ and $\mathcal Y$ have nonempty interiors in $\mathbb R^{X}$ and $\mathbb R^{Y}$, a single-index representation of the multidimensional heterogeneity exists if and only if $\operatorname{rank} Q \le 1$.

With two skills and two attributes, $\operatorname{rank} Q \le 1$ means $\det Q = 0$.

## Depends on

- [Bilinear flow surplus with multidimensional skills and job attributes](bilinear-flow-surplus-with-multidimensional-types.md)

## Proof depends on

- [Bilinear flow surplus with multidimensional skills and job attributes](bilinear-flow-surplus-with-multidimensional-types.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), used with both fields equal to $\mathbb R$

*Only if.* Suppose $\xi(x, y) = \tilde\xi(I(x), J(y))$ with $\tilde\xi$, $I$, $J$ twice differentiable, and fix an interior point $(x, y)$. Differentiating along the coordinate line $t \mapsto y + t e_j$ by the one-variable chain rule gives $\partial_{y_j}\xi(x, y) = \partial_2\tilde\xi(I(x), J(y))\, \partial_j J(y)$, and differentiating this along $t \mapsto x + t e_k$ gives $\partial_{x_k}\partial_{y_j}\xi(x, y) = \partial_1\partial_2\tilde\xi(I(x), J(y))\, \partial_k I(x)\, \partial_j J(y)$. Since $\xi$ is bilinear, the left side is $q_{kj}$. Hence $Q = \alpha\,\beta^\top$ with $\alpha_k = \partial_1\partial_2\tilde\xi(I(x), J(y))\,\partial_k I(x)$ and $\beta_j = \partial_j J(y)$, so every column of $Q$ is a multiple of $\alpha$ and $\operatorname{rank} Q \le 1$.

*If.* If $\operatorname{rank} Q \le 1$, the columns of $Q$ lie in a subspace spanned by one vector $q_x$, so $Q = q_x q_y^\top$ for some $q_y \in \mathbb R^{Y}$ (take $q_x = 0$ when $Q = 0$). Then $\xi(x, y) = [q_x^\top(x + a)]\,[q_y^\top(y - b)]$, which is $\tilde\xi(I(x), J(y))$ for $\tilde\xi(s, t) = st$, $I(x) = q_x^\top(x + a)$ and $J(y) = q_y^\top(y - b)$, all of them smooth.

This argument follows the source's proof: the source passes through the vanishing of all $2 \times 2$ minors of $Q$, while the factorization above reads the rank bound off directly; the source's converse prints $q_y^\top y$ for $q_y^\top(y - b)$.

## Sources
- I. Lindenlaub and F. Postel-Vinay, "Multidimensional sorting under random search", *Journal of Political Economy* 131(12):3497–3539, 2023, <https://doi.org/10.1086/725362>: Theorem 4 (journal p. 3525) and its proof in Appendix B6 (p. 3537), and the remark after the proof on the two-dimensional case. The page adds the interior condition on the type sets, which the proof's differentiation uses, and takes real-valued indices, as on the definition page.
