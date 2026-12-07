# Weber set

Let $N$ be a finite nonempty set of players with $n = |N|$, and let $v$ be a cooperative game with transferable utility on $N$, so that $v(\emptyset) = 0$. Payoff vectors are functions $x \colon N \to \mathbb{R}$, the elements of $\mathbb{R}^N$ with coordinatewise addition and scalar multiplication. An order of arrival is a bijection $\sigma \colon \{1, \dots, n\} \to N$: player $\sigma(k)$ arrives $k$-th, after its predecessors $\sigma(1), \dots, \sigma(k-1)$. The marginal vector of $\sigma$ is the payoff vector $m^\sigma(v) \in \mathbb{R}^N$ that gives each player its marginal contribution to the coalition of its predecessors:

$$
m^\sigma_{\sigma(k)}(v) = v(\{\sigma(1), \dots, \sigma(k)\}) - v(\{\sigma(1), \dots, \sigma(k-1)\}), \qquad k = 1, \dots, n.
$$

The Weber set $W(v) \subseteq \mathbb{R}^N$ is the convex hull of the marginal vectors of all $n!$ orders of arrival, that is, the set of their convex combinations

$$
W(v) = \Bigl\{ \sum_{\sigma} \lambda_\sigma\, m^\sigma(v) \Bigm| \lambda_\sigma \ge 0 \text{ for every } \sigma,\ \sum_{\sigma} \lambda_\sigma = 1 \Bigr\},
$$

where both sums run over all orders of arrival $\sigma$. Equivalently, $W(v)$ is the smallest convex subset of $\mathbb{R}^N$ that contains every marginal vector.

## Expansion

Statement prerequisites:

- [Cooperative game with transferable utility](coop-game.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)

## Sources

- [Hans Peters, *Game Theory: A Multi-Leveled Approach*](https://doi.org/10.1007/978-3-662-46950-7_18), 2nd ed., Springer (2015), chapter 18, §18.1, Definition 18.1, p. 327; the marginal-vector formula also appears in the proof of Theorem 18.3, p. 328.
- [Boyd and Vandenberghe, *Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), §2.1.4, pp. 23–24, for the two descriptions of a convex hull.
- ATLAS: [the marginal vector of an arrival order](https://github.com/facebookresearch/atlas-lean/blob/19bf65ce03dd92444fff0452f792f32bfa6f1145/MathlibExt/GameTheory/ShapleyRandomOrder.lean#L308-L310).
