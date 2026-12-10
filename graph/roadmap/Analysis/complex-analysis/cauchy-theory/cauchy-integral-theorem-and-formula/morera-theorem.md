# Morera's theorem

Let $G \subseteq \mathbb{C}$ be a region (a connected open set) and let $f : G \to \mathbb{C}$ be continuous. Suppose that

$$
\int_\gamma f = 0
$$

for every closed piecewise smooth path $\gamma$ whose image lies in $G$. Then $f$ is holomorphic in $G$: at every $z_0 \in G$ the difference quotient $(f(z) - f(z_0))/(z - z_0)$ has a limit as $z \to z_0$.

Here a path is a continuous map $\gamma : [a, b] \to \mathbb{C}$ on a closed bounded interval, and it is closed when $\gamma(a) = \gamma(b)$. It is smooth when $\gamma'(t)$ exists for $a < t < b$, is continuous and nonzero there, and has one-sided limits at $a$ and at $b$. It is piecewise smooth when there are points $a = c_0 < c_1 < \dots < c_m = b$ such that $\gamma$ is smooth on each $[c_{j-1}, c_j]$ (the one-sided derivatives at the $c_j$ need not agree), and then

$$
\int_\gamma f = \sum_{j=1}^{m} \int_{c_{j-1}}^{c_j} f(\gamma(t))\,\gamma'(t)\,dt .
$$

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Holomorphic functions are infinitely differentiable](holomorphic-is-infinitely-differentiable.md)

## Expansion

Attach a page for the antiderivative that the cited proof uses: BMPS Theorem 4.2.9 (§4.2, p. 66), that a continuous function on a region whose integrals over all closed piecewise smooth paths in the region vanish has an antiderivative there, given by integrating along paths from a fixed base point.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Corollary 5.2.1, §5.2, p. 84; paths, smooth paths, and closed paths are Definitions 1.4.11 and 1.4.14, §1.4, pp. 13–15, and the integral along a piecewise smooth path is Definition 4.1.1 with the paragraph after it, §4.1, pp. 60–61.
