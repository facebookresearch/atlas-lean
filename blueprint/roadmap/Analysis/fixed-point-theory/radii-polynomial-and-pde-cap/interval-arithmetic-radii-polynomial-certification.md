# Soundness of interval-arithmetic radii-polynomial certification

Evaluating the radii polynomial in outward-rounded rational or floating-point interval arithmetic certifies the real Banach-space contraction inequality whenever the upper endpoint of the computed interval enclosure at a rational radius $r_0 > 0$ is strictly negative.

**Theorem.** Let $X, Y, F, \bar{x}, A, R$ satisfy the hypotheses of the radii polynomial theorem, and let $\mathbf{Y}_0 = [\underline{Y}_0, \overline{Y}_0]$, $\mathbf{Z}_0 = [\underline{Z}_0, \overline{Z}_0]$, and $\mathbf{Z}_2 = [\underline{Z}_2, \overline{Z}_2]$ be rational (or outward-rounded machine) intervals enclosing exact valid bounds $Y_0, Z_0, Z_2 \ge 0$:

$$
\|A F(\bar{x})\|_X \le \overline{Y}_0, \qquad \|I_X - A DF(\bar{x})\|_{\mathcal{B}(X)} \le \overline{Z}_0, \qquad \sup_{x \in \overline{B}_r(\bar{x})} \|A(DF(x) - DF(\bar{x}))\|_{\mathcal{B}(X)} \le \overline{Z}_2 r
$$

for all $r \in (0, R]$. Let $r_0 \in \mathbb{Q} \cap (0, R]$ and let $\mathbf{P}(r_0) = [\underline{P}, \overline{P}]$ be an outward-rounded interval evaluation of $\mathbf{Y}_0 + (\mathbf{Z}_0 - 1) r_0 + \mathbf{Z}_2 r_0^2$. If $\overline{P} < 0$, then:

1. $\overline{Z}_0 + \overline{Z}_2 r_0 < 1$ and the exact radii polynomial satisfies $p(r_0) \le \overline{Y}_0 + (\overline{Z}_0 - 1) r_0 + \overline{Z}_2 r_0^2 \le \overline{P} < 0$.
2. Consequently, $F$ has a unique zero $x^*$ in $\overline{B}_{r_0}(\bar{x})$, verified solely from finite exact rational (or directed-rounding) inequalities.

## Depends on

- [Radii polynomial theorem for Banach-space fixed-point enclosures](radii-polynomial-fixed-point-enclosure-theorem.md)
- [Rational interval](../../numerical-analysis/certified-numerical-analysis/rat-interval.md)
- [Interval enclosure](../../numerical-analysis/certified-numerical-analysis/encloses.md)
- [Interval evaluation encloses the range](../../numerical-analysis/interval-arithmetic/interval-evaluation-encloses-the-range.md)

## Proof depends on

- [Radii polynomial theorem for Banach-space fixed-point enclosures](radii-polynomial-fixed-point-enclosure-theorem.md)
- [Rational interval](../../numerical-analysis/certified-numerical-analysis/rat-interval.md)
- [Interval enclosure](../../numerical-analysis/certified-numerical-analysis/encloses.md)
- [Interval evaluation encloses the range](../../numerical-analysis/interval-arithmetic/interval-evaluation-encloses-the-range.md)

## Sources

- R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*, Society for Industrial and Applied Mathematics (2009), Chapters 4–5, [DOI:10.1137/1.9780898717716](https://doi.org/10.1137/1.9780898717716).
- M. T. Nakao, M. Plum, and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted Proofs for Partial Differential Equations*, Springer Series in Computational Mathematics 53, Springer (2019), Chapter 2, [DOI:10.1007/978-981-13-7669-6](https://doi.org/10.1007/978-981-13-7669-6).
