# A lower bound on a secant slope to a critical point

Take $P\in\mathbb C[X]$ of degree $d\ge2$ and a point $z\in\mathbb C$ with $P'(z)\ne0$. There is a point $\zeta\in\mathbb C$ with $P'(\zeta)=0$ for which

$$
\left|\frac{P(\zeta)-P(z)}{\zeta-z}\right|\ge\frac{|P'(z)|}{d\,4^d}.
$$

The secant denominator is nonzero because $z$ is not critical and $\zeta$ is. The critical point is chosen for the given $P$ and $z$; the estimate does not require every critical point to work.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomial-ring.md), here with complex coefficients, for the polynomial whose formal derivative is evaluated at $z$ and $\zeta$.
- [Finitely many critical values](../finite-set-of-critical-value.md), for the terminology: a critical point is a zero of the polynomial derivative, and its image is a critical value.
- The complex modulus, used to measure the secant slope and the derivative; see Dubinin–Sugawa, §1, pp. 1–2 of the cited manuscript.

## Proof depends on

- Dubinin–Sugawa, §2, p. 3: translate the prescribed point to the origin, subtract its polynomial value and divide by the leading coefficient. For this normalized polynomial the derivative at zero is expressed by the product of its critical points, with multiplicities, in (2.1).
- Dubinin–Sugawa, §2, p. 3: the unbranched covering outside the lemniscate containing the critical points gives the exterior inverse branch in (2.2); its univalence and normalization give a normalized univalent map of the unit disk.
- [Koebe quarter theorem](../../../../../Analysis/complex-analysis/geometric-function-theory/univalent-functions/koebe-quarter-theorem/koebe-quarter.md), for the critical-point bound (2.3); the proof on pp. 3–4 uses it at a point with largest critical-value modulus together with (2.1).

## Expansion

Keep the chosen noncritical point and the original polynomial in the statement. In the normalized proof keep both the monic condition and the vanishing constant coefficient.

## Sources

- Vladimir Dubinin and Toshiyuki Sugawa, [*Dual mean value problem for complex polynomials*](https://doi.org/10.3792/pjaa.85.135), *Proceedings of the Japan Academy, Series A, Mathematical Sciences* **85** (2009), no. 9, 135–137. Locators refer to [arXiv:0906.4605v1](https://arxiv.org/abs/0906.4605v1): critical points and values, p. 1; Theorem 1, p. 2; normalization and proof in §2, pp. 3–4.
