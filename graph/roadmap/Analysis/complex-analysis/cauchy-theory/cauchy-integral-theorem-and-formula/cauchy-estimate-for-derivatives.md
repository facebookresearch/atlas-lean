# Cauchy's estimate for derivatives

Let $w \in \mathbb{C}$, $R > 0$ and $M \in \mathbb{R}$, and let $f$ be holomorphic (complex-differentiable at every point) on the open disc $D[w, R] = \{z \in \mathbb{C} : |z - w| < R\}$ with $|f(z)| \le M$ for all $z \in D[w, R]$. Then for every integer $k \ge 0$ the $k$-th complex derivative of $f$ at the centre satisfies

$$
\bigl|f^{(k)}(w)\bigr| \le \frac{k!\,M}{R^k},
$$

where $f^{(0)} = f$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the open disc in the complex plane.
- [Holomorphic functions are infinitely differentiable](holomorphic-is-infinitely-differentiable.md)

## Proof depends on

- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): applied to circles of radius less than $R$.
- [Cauchy estimates along a complex line](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-apply-diag-le.md): with $E = \mathbb{C}$, $x = w$, $y = r$ and the open disc $D[w, R]$, where the $k$-th derivative of $f$ at $w$ applied to $(r, \dots, r)$ is $r^k f^{(k)}(w)$.

## Expansion

- Prove that for every real $r$ with $0 < r < R$ and every integer $k \ge 0$, $f^{(k)}(w) = \frac{k!}{2\pi i} \int_{|\zeta - w| = r} \frac{f(\zeta)}{(\zeta - w)^{k+1}} \, d\zeta$, with the circle oriented counterclockwise (Lebl, 2026, version 1.10, Theorem 3.3.4, pp. 74–75).
- Prove that for $f$ holomorphic near $w$, every $k \ge 0$ and real $r$, $D^k f(w)(r, \dots, r) = r^k f^{(k)}(w)$ (not covered in Lebl, 2026, version 1.10, Section 3.3).
- Prove that for every real $r$ with $0 < r < R$ and every integer $k \ge 0$, $\bigl|f^{(k)}(w)\bigr| \, r^k \le k! \, M$ ([Cauchy estimates along a complex line](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-apply-diag-le.md)).

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Theorem 3.3.8 (p. 79): the estimate on each inner circle, with its radius tending to $R$; the normalized open-disc estimate is posed as an exercise in Exercise 3.3.25(a), p. 79. Theorems 3.3.3–3.3.4 (pp. 74–75) give the derivatives and their integral formula; Proposition 3.1.8 (pp. 57–58) gives the ML bound.
- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Corollaries 8.1.12 and 8.1.13 (§8.1, p. 124).

## Related topics

- [Cauchy's estimate for the coefficients of the Cauchy power series](../contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Cauchy estimates on a ball](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-le-of-forall-mem-cl.md)
