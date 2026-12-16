# Laurent-series classification of isolated singularities

Let $z_0$ be an [isolated singularity](isolated-singularity-and-its-types.md) of a function $f$, and let

$$f(z) = \sum_{k \in \mathbb{Z}} c_k (z - z_0)^k$$

be its [Laurent series](../laurent-expansion.md) centred at $z_0$, converging to $f(z)$ at every $z$ of some punctured disc $\{z \in \mathbb{C} : 0 < |z - z_0| < r\}$ with $r > 0$. Call a negative exponent of the series an integer $k < 0$ with $c_k \neq 0$. Then:

1. $z_0$ is a removable singularity of $f$ if and only if the series has no negative exponent, that is, it is a power series;
2. $z_0$ is a pole of $f$ if and only if the series has at least one and only finitely many negative exponents; in that case the order of the pole is the largest integer $k$ with $c_{-k} \neq 0$;
3. $z_0$ is an essential singularity of $f$ if and only if the series has infinitely many negative exponents.

## Depends on

- [Isolated singularity, removable singularity, pole and essential singularity](isolated-singularity-and-its-types.md)
- [Pole multiplicity](../../../../special-functions/elliptic-functions/pole-sets-and-elliptic-order-of-meromorphic-elli/pole-multiplicity.md)
- [Laurent expansion on an annulus](../laurent-expansion.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [A pole is a quotient $g(z)/(z - z_0)^m$ with $g(z_0) \neq 0$](pole-as-quotient-by-a-power.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Laurent coefficients from a log-modulus fibre](../../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-coefficients-on-a-fibre.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), edition 1.6 (August 2025), §8.3, Definition 8.3.1, p. 128, and §9.1, Proposition 9.1.10, pp. 142–143, for the classification and pole order. In part (b) the proof takes a nonzero leading negative-power coefficient. Its inputs are the pole factorization (Corollary 9.1.7, p. 141), the open-disc Taylor expansion (Theorem 8.1.8, p. 123), and one-variable Laurent uniqueness (Corollary 8.3.7, p. 131).
