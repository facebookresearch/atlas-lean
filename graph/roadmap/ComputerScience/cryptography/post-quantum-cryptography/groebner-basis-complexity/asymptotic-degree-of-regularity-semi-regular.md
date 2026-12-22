# Asymptotic degree of regularity of semi-regular quadratic sequences

For a semi-regular sequence of $m = \lfloor \alpha n \rfloor$ homogeneous quadratic polynomials in $n$ variables, saddle-point analysis of the Hilbert series yields an explicit linear asymptotic expansion $d_{\mathrm{reg}} = c(\alpha) n + O(n^{1/3})$ over large fields ($\alpha > 1$) and over $\mathbb{F}_2$ ($\alpha \ge 1$).

Fix a constant ratio $\alpha$ and consider a family of semi-regular sequences of $m = \lfloor \alpha n \rfloor$ homogeneous quadratic polynomials ($d_i = 2$) in $n$ variables as $n \to \infty$.

**Theorem (Bardet–Faugère–Salvy–Yang, 2005; Bardet–Faugère–Salvy–Spaenlehauer, 2013).**

1. **Large-field semi-regular quadratics ($\alpha > 1$).** For semi-regular homogeneous quadratic sequences over a field $k$ (without field equations), the degree of regularity satisfies

$$
d_{\mathrm{reg}} = \left(\alpha - \frac{1}{2} - \sqrt{\alpha(\alpha - 1)}\right) n + O(n^{1/3}) \qquad (n \to \infty).
$$

2. **Boolean ($\mathbb{F}_2$) semi-regular quadratics ($\alpha \ge 1$).** Working modulo the homogeneous field equations $x_j^2$ over $\mathbb{F}_2$, the degree of regularity satisfies

$$
d_{\mathrm{reg}} = \left(-\alpha + \frac{1}{2} + \frac{1}{2}\sqrt{2\alpha^2 - 10\alpha - 1 + 2(\alpha + 2)\sqrt{\alpha(\alpha + 2)}}\right) n + O(n^{1/3}) \qquad (n \to \infty).
$$

## Expansion

(i) Derive the Cauchy integral representations for $[t^d](1-t^2)^m/(1-t)^n$ and $[t^d](1+t)^n/(1+t^2)^m$ with $m=\lfloor\alpha n\rfloor$. (ii) Locate the positive real saddle at the coefficient transition and prove its uniqueness in the relevant contour range for the field case $\alpha>1$ and the Boolean case $\alpha\ge 1$. The linked Boolean critical-value formula evaluates the limiting function at its first positive critical point; it does not show that this point controls the first nonpositive coefficient of the homogeneous series. (iii) Justify the Airy-function approximation at saddle coalescence and show that it controls the first nonpositive coefficient with an $O(n^{1/3})$ remainder in both cases. (iv) Prove the exact comparison of the field and Boolean leading constants on their common range $\alpha>1$.

## Depends on

- [Degree of regularity of a semi-regular sequence via Hilbert series](degree-of-regularity-hilbert-series-formula.md)
- [Semi-regular polynomial sequence](semi-regular-polynomial-sequence.md)

## Proof depends on


- [Degree of regularity of a semi-regular sequence via Hilbert series](degree-of-regularity-hilbert-series-formula.md)
- [Semi-regular polynomial sequence](semi-regular-polynomial-sequence.md)
- [Value of the limiting Boolean saddle function at its first critical point](boolean-limiting-saddle-value.md)

## Sources

- M. Bardet, J.-C. Faugère, B. Salvy, and B.-Y. Yang, "Asymptotic Behaviour of the Degree of Regularity of Semi-Regular Polynomial Systems", *MEGA 2005*, Theorem 3 ([MEGA 2005 PDF](https://homepage.iis.sinica.edu.tw/papers/byyang/2396-F.pdf)).
- M. Bardet, J.-C. Faugère, B. Salvy, and P.-J. Spaenlehauer, "On the complexity of solving quadratic Boolean systems", *Journal of Complexity* 29(1), 2013, Proposition 7 ([DOI 10.1016/j.jco.2012.07.001](https://doi.org/10.1016/j.jco.2012.07.001)).
