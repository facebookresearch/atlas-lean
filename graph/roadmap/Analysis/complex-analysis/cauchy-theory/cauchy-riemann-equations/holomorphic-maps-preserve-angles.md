# Local angle preservation at a point of nonzero complex derivative

A *smooth path* is a continuous map $\gamma : [a, b] \to \mathbb{C}$, for real numbers $a < b$, whose derivative $\gamma'$ exists on $(a, b)$ and has one-sided limits at $a$ and $b$, taken as $\gamma'(a)$ and $\gamma'(b)$, such that $\gamma'$ is continuous and nonzero on $[a, b]$. Its tangent vector at a parameter $t$ is $\gamma'(t)$, viewed as a vector of $\mathbb{R}^2 = \mathbb{C}$.

Let $f : G \to \mathbb{C}$ be holomorphic at $p \in G \subseteq \mathbb{C}$, with $f'(p) \neq 0$. Suppose two smooth paths $\gamma_1$ and $\gamma_2$ meet at $p = \gamma_1(t_1) = \gamma_2(t_2)$ and their tangent vectors there form an angle $\varphi$. On sufficiently small parameter intervals about $t_1$ and $t_2$ within their respective domains, $f \circ \gamma_1$ and $f \circ \gamma_2$ are smooth paths. Their tangent vectors at the meeting point $f(p)$ form the same angle $\varphi$.

## Depends on

- [Holomorphic function](holomorphic-function.md)
- [Complex derivative at a point](complex-derivative.md)
- [Path in a topological space](../../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): the underlying path after rescaling its parameter interval.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Holomorphic functions are infinitely differentiable](../cauchy-integral-theorem-and-formula/holomorphic-is-infinitely-differentiable.md): continuity of $f'$ near the meeting point, used in the Expansion step
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the derivative of $f \circ \gamma$ at $t$ is $f'(\gamma(t))\,\gamma'(t)$.

## Expansion

Attach that a function differentiable in a region is infinitely differentiable, so that $f'$ is continuous on a disk about $p$ (Beck et al., Corollary 5.1.6, §5.1, p. 83).

- Prove that if $G\subseteq\mathbb C$ is a region and $f:G\to\mathbb C$ is complex-differentiable at every point of $G$, then $f$ is infinitely differentiable in $G$ and all partial derivatives of $f$ of every order in $x$ and $y$ exist and are continuous on $G$ ([Holomorphic functions are infinitely differentiable](../cauchy-integral-theorem-and-formula/holomorphic-is-infinitely-differentiable.md)).
- Prove that if $f$ is holomorphic at $p$ and $\gamma$ is a smooth path with $\gamma(0)=p$ and $0$ an interior point of its parameter interval, then $\frac{d}{dt}f(\gamma(t))\big|_{t=0}=f'(p)\gamma'(0)$ ([Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)).
- Prove that multiplying two nonzero vectors of $\mathbb C$ by the same nonzero complex number leaves the angle between them unchanged (Beck, Marchesi, Pixton and Sabalka, 2025, §2.2, proof of Proposition 2.2.6, p. 28).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), edition 1.6 (August 2025), §2.2, Proposition 2.2.6 and its tangent-vector computation, p. 28, for preservation of the angle at the meeting point. The image-path regularity here is local: the derivative is continuous near that point by §5.1, Corollary 5.1.6, p. 83. Smooth paths and their endpoint convention are Definition 1.4.11 and its footnote, pp. 13–14. The source states the smooth-image conclusion for the whole paths; the page states it on small parameter intervals about the meeting point (not read; unverified).
