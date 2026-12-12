# Macaulay bound on the degree of regularity

For a zero-dimensional homogeneous system of $m \ge n$ polynomials of degrees $d_1, \dots, d_m \ge 1$ in $n$ variables whose first $n$ polynomials form a regular sequence, the degree of regularity satisfies Macaulay's bound $d_{\mathrm{reg}} \le 1 + \sum_{i=1}^n (d_i - 1)$.

Let $k$ be a field, $n \ge 1$, and $R = k[x_1, \dots, x_n]$. Let $f_1, \dots, f_m \in R$ ($m \ge n$) be homogeneous polynomials of positive degrees $d_1 \ge d_2 \ge \dots \ge d_m \ge 1$ generating an ideal $I = \langle f_1, \dots, f_m \rangle$.

**Theorem (Macaulay bound).** If the first $n$ polynomials $f_1, \dots, f_n$ form a regular sequence in $R$ (equivalently, $\langle f_1, \dots, f_n \rangle$ defines the empty projective variety over $\bar{k}$), then the degree of regularity of $I$ satisfies

$$
d_{\mathrm{reg}}(I) \le 1 + \sum_{i=1}^n (d_i - 1),
$$

with equality when $m = n$. For a quadratic regular sequence ($d_1 = \dots = d_n = 2$), this simplifies to $d_{\mathrm{reg}}(I) \le n + 1$. Because $(R/I)_d = 0$ for all $d \ge d_{\mathrm{reg}}(I)$, for **every** monomial order $\prec$ on $R$ every element of the reduced $\prec$-Gröbner basis of $I$ has total degree at most $d_{\mathrm{reg}}(I)$.

## Proof sketch

Let $J = \langle f_1, \dots, f_n \rangle \subseteq I$. Since $f_1, \dots, f_n$ is a regular sequence, $H_{R/J}(t) = \prod_{i=1}^n (1 - t^{d_i}) / (1 - t)^n = \prod_{i=1}^n (1 + t + \dots + t^{d_i - 1})$, which is a polynomial of exact degree $D_0 = \sum_{i=1}^n (d_i - 1)$. Therefore $(R/J)_d = 0$ for all $d \ge D_0 + 1$. Because $J \subseteq I$, $(R/I)_d$ is a quotient of $(R/J)_d$, hence vanishes for all $d \ge D_0 + 1$, giving $d_{\mathrm{reg}}(I) \le D_0 + 1$ with equality when $I = J$. Since $I_d = R_d$ for all $d \ge d_{\mathrm{reg}}(I)$, every monomial of degree $d_{\mathrm{reg}}(I)$ belongs to $\mathrm{in}_{\prec}(I)$ for every monomial order $\prec$, so no minimal generator of $\mathrm{in}_{\prec}(I)$ can have degree exceeding $d_{\mathrm{reg}}(I)$.

## Depends on

- [Hilbert series of a graded quotient by a regular sequence](hilbert-series-of-graded-quotient-and-regular-sequence.md)
- [Semi-regular polynomial sequence](semi-regular-polynomial-sequence.md)

## Proof depends on

- [Hilbert series of a graded quotient by a regular sequence](hilbert-series-of-graded-quotient-and-regular-sequence.md)
- [Semi-regular polynomial sequence](semi-regular-polynomial-sequence.md)
- [Gröbner basis](../../../../RingTheory/ideals-and-constructions/gr-bner-bases/is-groebner-basis.md)

## Sources

- D. Lazard, "Gröbner bases, Gaussian elimination and resolution of systems of algebraic equations", *EUROCAL 1983*, LNCS 162, Springer, 1983, Theorem 2 ([DOI 10.1007/3-540-12868-9_99](https://doi.org/10.1007/3-540-12868-9_99)).
- M. Bardet, J.-C. Faugère, and B. Salvy, "On the complexity of the $F_5$ Gröbner basis algorithm", *Journal of Symbolic Computation* 70, 2015, Section 2 ([DOI 10.1016/j.jsc.2014.09.025](https://doi.org/10.1016/j.jsc.2014.09.025)).
