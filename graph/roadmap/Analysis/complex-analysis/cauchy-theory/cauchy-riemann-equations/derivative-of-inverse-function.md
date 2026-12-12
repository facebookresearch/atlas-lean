# Derivative of the inverse of a complex-differentiable bijection

Let $G, H \subseteq \mathbb{C}$ be open sets, let $f : G \to H$ be a bijection and let $g : H \to G$ be its inverse, so that $f(g(w)) = w$ for all $w \in H$ and $g(f(z)) = z$ for all $z \in G$. Let $w_0 \in H$. Suppose that $f$ is differentiable at $g(w_0)$ with $f'(g(w_0)) \neq 0$, and that $g$ is continuous at $w_0$. Then $g$ is differentiable at $w_0$ and

$$g'(w_0) = \frac{1}{f'(g(w_0))}.$$

## Depends on

- [Complex derivative at a point](complex-derivative.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.

## Expansion

Attach the rule for passing a limit through a function continuous at the limiting value (Beck et al., Proposition 2.1.11, §2.1, p. 25).

## Related topics

- [The derivative of the inverse of an injective holomorphic map](../../geometric-function-theory/injective-holomorphic-maps/has-deriv-at-inv-fun-on.md): the version for a map complex differentiable and injective on an open set.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Proposition 2.2.8, §2.2, pp. 28–29; bijections and inverse functions are Definition 2.2.7, p. 28.
