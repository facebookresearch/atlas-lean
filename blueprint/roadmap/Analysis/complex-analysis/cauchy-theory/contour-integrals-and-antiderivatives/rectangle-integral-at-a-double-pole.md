# The rectangle integral at a double pole

Let $R$ be a closed axis-parallel rectangle in $\mathbb{C}$, let $c$ be a point of its interior, and let $\psi$ be
holomorphic on an open set containing $R$.

**Lemma.**

$$\oint_{\partial R} \frac{\psi(s)}{(s - c)^2} \, ds = 2\pi i \, \psi'(c).$$

## Proof

Write $\psi(s) = \psi(c) + \psi'(c)(s - c) + (s - c)^2 k(s)$ with $k$ holomorphic on the same open set
([the second-order divided difference](../../../../NumberTheory/quadratic-forms-sums-of-squares/binary-quaternary-forms/goldfeld-oesterle-class-number-criterion-proof/second-order-divided-difference-holomorphic.md)). On $\partial R$ the integrand is then
$\psi(c)(s - c)^{-2} + \psi'(c)(s - c)^{-1} + k(s)$. The first term integrates to $0$ on $\partial R$, as
$-(s - c)^{-1}$ is an antiderivative on each side and the four contributions telescope; the second gives
$2\pi i \, \psi'(c)$, and the third gives $0$ by the Cauchy–Goursat theorem.

## Depends on

- [Boundary integral over a rectangle](../contour-integrals-over-rectangles/boundary-integral.md)

## Proof depends on

- [The second-order divided difference of a holomorphic function is holomorphic](../../../../NumberTheory/quadratic-forms-sums-of-squares/binary-quaternary-forms/goldfeld-oesterle-class-number-criterion-proof/second-order-divided-difference-holomorphic.md)
- [Rectangle integral of the Cauchy kernel at an interior point](../contour-integrals-over-rectangles/boundary-integral-of-bounds-inv-sub-eq-t-2.md)
- [Cauchy–Goursat theorem for rectangles](../contour-integrals-over-rectangles/boundary-integral-eq-zero.md)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.2 (p. 315),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): the residue at $s = 1$ in (3.2.1).
