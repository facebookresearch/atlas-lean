# Degree of regularity of a semi-regular sequence via Hilbert series

For a semi-regular sequence of homogeneous polynomials of degrees $d_1, \dots, d_m$ in $n$ variables, the degree of regularity $d_{\mathrm{reg}}$ equals the index of the first non-positive coefficient of $\prod_{i=1}^m (1 - t^{d_i}) / (1 - t)^n$ over a field, or $(1+t)^n / \prod_{i=1}^m (1+t^{d_i})$ over $\mathbb{F}_2$.

For a formal power series $S(t) = \sum_{d \ge 0} s_d t^d \in \mathbb{Z}[[t]]$, write $[S(t)]_+$ for the polynomial obtained by truncating $S(t)$ immediately before its first non-positive coefficient, and write $\mathrm{ind}(S) = \min \{ d \ge 0 : s_d \le 0 \}$ (or $\infty$ if all $s_d > 0$).

**Theorem (Bardet, 2004; Bardet–Faugère–Salvy–Yang, 2005; Bardet–Faugère–Salvy–Spaenlehauer, 2013).**

1. **Field case.** Let $f_1, \dots, f_m \in k[x_1, \dots, x_n]$ ($m > n$) be a homogeneous sequence of degrees $d_1, \dots, d_m \ge 1$ generating an Artinian ideal $I$. Then $(f_1, \dots, f_m)$ is semi-regular if and only if the Hilbert series of $R/I$ satisfies

$$
H_{R/I}(t) = \left[ \frac{\prod_{i=1}^m (1 - t^{d_i})}{(1 - t)^n} \right]_+,
$$

and in that case its degree of regularity is $d_{\mathrm{reg}}(I) = \mathrm{ind}\!\left(\frac{\prod_{i=1}^m (1 - t^{d_i})}{(1 - t)^n}\right)$.
2. **Boolean ($\mathbb{F}_2$) case.** Let $f_1, \dots, f_m \in B = \mathbb{F}_2[x_1, \dots, x_n] / \langle x_1^2, \dots, x_n^2 \rangle$ be homogeneous of degrees $d_1, \dots, d_m \ge 1$ generating $I \subseteq B$. Then $(f_1, \dots, f_m)$ is semi-regular over $\mathbb{F}_2$ if and only if

$$
H_{B/I}(t) = \left[ \frac{(1 + t)^n}{\prod_{i=1}^m (1 + t^{d_i})} \right]_+,
$$

and $d_{\mathrm{reg}}(I) = \mathrm{ind}\!\left(\frac{(1 + t)^n}{\prod_{i=1}^m (1 + t^{d_i})}\right)$.

## Proof sketch

In the field case, for every $d < d_{\mathrm{reg}}(I)$ the semi-regularity injectivity condition yields the exact same short exact sequences $0 \to (R/I_{i-1})_{d - d_i} \to (R/I_{i-1})_d \to (R/I_i)_d \to 0$ as for a regular sequence, so the coefficients of $H_{R/I}(t)$ agree with $\prod_{i=1}^m (1 - t^{d_i}) / (1 - t)^n$ in every degree $d < d_{\mathrm{reg}}(I)$, while in degree $d = d_{\mathrm{reg}}(I)$ surjectivity of the degree-$d$ Macaulay map makes the coefficient $\le 0$ and $(R/I)_d = 0$. In the Boolean ring $B$, the Hilbert series of $B$ is $(1 + t)^n$; modulo the trivial syzygy $f_i^2 = 0$, the exact sequence $0 \to (B/I_i)_{d - d_i} \xrightarrow{\cdot f_i} (B/I_{i-1})_d \to (B/I_i)_d \to 0$ for $d < d_{\mathrm{reg}}(I)$ gives $(1 + t^{d_i}) H_{B/I_i}(t) = H_{B/I_{i-1}}(t) \bmod t^{d_{\mathrm{reg}}}$, yielding $(1+t)^n / \prod (1+t^{d_i})$.

## Depends on

- [Semi-regular polynomial sequence](semi-regular-polynomial-sequence.md)
- [Hilbert series of a graded quotient by a regular sequence](hilbert-series-of-graded-quotient-and-regular-sequence.md)
- [Hilbert Series](../../../../RingTheory/syzygies-and-resolutions/hilbert-series-of-graded-modules/multigraded-hilbert-series/hilbert-series.md)

## Proof depends on

- [Semi-regular polynomial sequence](semi-regular-polynomial-sequence.md)
- [Hilbert series of a graded quotient by a regular sequence](hilbert-series-of-graded-quotient-and-regular-sequence.md)
- [Hilbert Series](../../../../RingTheory/syzygies-and-resolutions/hilbert-series-of-graded-modules/multigraded-hilbert-series/hilbert-series.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

- M. Bardet, *Étude des systèmes algébriques surdéterminés. Applications aux codes correcteurs et à la cryptographie*, PhD thesis, Université Paris 6, 2004, Chapter 3.
- M. Bardet, J.-C. Faugère, B. Salvy, and B.-Y. Yang, "Asymptotic Behaviour of the Degree of Regularity of Semi-Regular Polynomial Systems", *MEGA 2005*, Section 2 ([MEGA 2005 PDF](https://homepage.iis.sinica.edu.tw/papers/byyang/2396-F.pdf)).
- M. Bardet, J.-C. Faugère, B. Salvy, and P.-J. Spaenlehauer, "On the complexity of solving quadratic Boolean systems", *Journal of Complexity* 29(1), 2013, Proposition 6 ([DOI 10.1016/j.jco.2012.07.001](https://doi.org/10.1016/j.jco.2012.07.001)).
