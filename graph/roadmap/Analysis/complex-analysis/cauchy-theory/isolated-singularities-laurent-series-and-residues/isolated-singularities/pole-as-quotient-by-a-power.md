# A pole is a quotient $g(z)/(z - z_0)^m$ with $g(z_0) \neq 0$

Let $z_0 \in \mathbb{C}$, $R > 0$, and let $f$ be holomorphic on the punctured disc $\check{D} = \{z \in \mathbb{C} : 0 < |z - z_0| < R\}$; write $D = \{z \in \mathbb{C} : |z - z_0| < R\}$. Then $f$ has a [pole](isolated-singularity-and-its-types.md) at $z_0$ if and only if there are a positive integer $m$ and a function $g : D \to \mathbb{C}$, holomorphic on $D$, with $g(z_0) \neq 0$ and

$$f(z) = \frac{g(z)}{(z - z_0)^m} \qquad \text{for every } z \in \check{D}.$$

At a pole the exponent $m$ is unique; it is called the order of the pole.

## Depends on

- [Isolated singularity, removable singularity, pole and essential singularity](isolated-singularity-and-its-types.md)
- [Pole multiplicity](../../../../special-functions/elliptic-functions/pole-sets-and-elliptic-order-of-meromorphic-elli/pole-multiplicity.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Limit criteria for removable singularities and poles](limit-criteria-for-removable-singularities-and-poles.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Corollary 9.1.7 and Definition 9.1.8, §9.1, p. 141 (the existence part is the proof of Proposition 9.1.6(b), pp. 140–141).
