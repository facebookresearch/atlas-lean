# Local angle preservation at a point of nonzero complex derivative

A *smooth path* is a continuous map $\gamma : [a, b] \to \mathbb{C}$, for real numbers $a < b$, whose derivative $\gamma'$ exists on $(a, b)$ and has one-sided limits at $a$ and $b$, taken as $\gamma'(a)$ and $\gamma'(b)$, such that $\gamma'$ is continuous and nonzero on $[a, b]$. Its tangent vector at a parameter $t$ is $\gamma'(t)$, viewed as a vector of $\mathbb{R}^2 = \mathbb{C}$.

Let $f : G \to \mathbb{C}$ be [holomorphic](holomorphic-function.md) at $p \in G \subseteq \mathbb{C}$, with $f'(p) \neq 0$. Suppose two smooth paths $\gamma_1$ and $\gamma_2$ meet at $p = \gamma_1(t_1) = \gamma_2(t_2)$ and their tangent vectors there form an angle $\varphi$. On sufficiently small parameter intervals about $t_1$ and $t_2$ within their respective domains, $f \circ \gamma_1$ and $f \circ \gamma_2$ are smooth paths. Their tangent vectors at the meeting point $f(p)$ form the same angle $\varphi$.

## Depends on

- [Holomorphic function](holomorphic-function.md)
- [Complex derivative at a point](complex-derivative.md)
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the underlying path after rescaling its parameter interval.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the derivative of $f \circ \gamma$ at $t$ is $f'(\gamma(t))\,\gamma'(t)$.

## Expansion

Attach that a function differentiable in a region is infinitely differentiable, so that $f'$ is continuous on a disk about $p$ (Beck et al., Corollary 5.1.6, §5.1, p. 83).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Proposition 2.2.6, §2.2, p. 28, where the angle between two paths at a common point is read, in the proof, as the angle between their tangent vectors there; smooth paths are Definition 1.4.11, §1.4, pp. 13–14, with its footnote on the endpoints.
