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

In particular, at the square Boolean boundary $\alpha = 1$ ($m = n$), the leading coefficient evaluates to $-\tfrac{1}{2} + \tfrac{1}{2}\sqrt{6\sqrt{3} - 9} \approx 0.08998$.

## Expansion

Decompose into (i) Cauchy integral representation of $[t^d](1-t^2)^m/(1-t)^n$ and $[t^d](1+t)^n/(1+t^2)^m$, (ii) location and uniqueness of the positive real saddle point for each $\alpha > 1$ (field case) and $\alpha \ge 1$ (Boolean case), (iii) Airy-function coalescence at the sign change giving the $O(n^{1/3})$ subleading term, and (iv) exact comparison of the large-field and $\mathbb{F}_2$ asymptotic constants.

## Depends on

- [Degree of regularity of a semi-regular sequence via Hilbert series](degree-of-regularity-hilbert-series-formula.md)
- [Semi-regular polynomial sequence](semi-regular-polynomial-sequence.md)

## Proof depends on

- [Degree of regularity of a semi-regular sequence via Hilbert series](degree-of-regularity-hilbert-series-formula.md)
- [Semi-regular polynomial sequence](semi-regular-polynomial-sequence.md)

## Sources

- M. Bardet, J.-C. Faugère, B. Salvy, and B.-Y. Yang, "Asymptotic Behaviour of the Degree of Regularity of Semi-Regular Polynomial Systems", *MEGA 2005*, Theorem 3 ([MEGA 2005 PDF](https://homepage.iis.sinica.edu.tw/papers/byyang/2396-F.pdf)).
- M. Bardet, J.-C. Faugère, B. Salvy, and P.-J. Spaenlehauer, "On the complexity of solving quadratic Boolean systems", *Journal of Complexity* 29(1), 2013, Proposition 7 ([DOI 10.1016/j.jco.2012.07.001](https://doi.org/10.1016/j.jco.2012.07.001)).
