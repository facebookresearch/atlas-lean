# Relative errors of the operations in Kahan's compensated summation

Let $p \ge 1$ be a natural number and let $\varepsilon = 2^{-p}$ be the unit roundoff. Let $x_1, \dots, x_N$, with $N \ge 2$, be binary floating-point numbers with $p$-bit significands, and let $s_j$, $y_j$ and $c_j$ be the running sums, corrected summands and corrections of Kahan's compensated summation of $x_1, \dots, x_N$, with every operation rounded by $\mathrm{fl}_p$, to nearest with ties to even and an unbounded exponent range. Then for every $j = 2, \dots, N$ there are real numbers $\eta_j$, $\sigma_j$, $\gamma_j$ and $\delta_j$ with $\lvert \eta_j \rvert, \lvert \sigma_j \rvert, \lvert \gamma_j \rvert, \lvert \delta_j \rvert \le \varepsilon$ such that

$$y_j = (x_j - c_{j-1})(1 + \eta_j), \qquad s_j = (s_{j-1} + y_j)(1 + \sigma_j),$$

$$c_j = \bigl[(s_j - s_{j-1})(1 + \gamma_j) - y_j\bigr](1 + \delta_j).$$

The page assumes base 2, so that the unit roundoff is $2^{-p}$, an unbounded exponent range, so that no operation overflows or underflows, and floating-point summands.

## Remarks

The source states these relations in its proof of Theorem 8: "In detail $s_0 = c_0 = 0$ and $y_k = x_k \ominus c_{k-1} = (x_k - c_{k-1})(1 + \eta_k)$ $s_k = s_{k-1} \oplus y_k = (s_{k-1} + y_k)(1 + \sigma_k)$ $c_k = (s_k \ominus s_{k-1}) \ominus y_k = [(s_k - s_{k-1})(1 + \gamma_k) - y_k](1 + \delta_k)$ where all the Greek letters are bounded by $\epsilon$." (Goldberg, Appendix, p. 46; the three relations are displayed). The page departs from that indexing: it numbers the steps of the algorithm as Theorem 8 prints it, "S = X[1]", "C = 0", "for j = 2 to N" (p. 34), instead of from $s_0 = c_0 = 0$. The source's $\epsilon$ is machine epsilon: "Setting $\epsilon = (\beta/2)\beta^{-p}$ to the largest of the bounds in (2), we can say that when a real number is rounded to the closest floating-point number, the relative error is always bounded by $\epsilon$, which is referred to as *machine epsilon*." (Section 1.2, p. 8).

The page adds base 2, so that $\varepsilon = 2^{-p}$, the unbounded exponent range and floating-point summands.

## Depends on

- [Kahan's compensated summation algorithm](kahan-summation-algorithm.md)
- [Round to nearest, ties to even](../../floating-point-rounding/fl.md)
- [Binary floating-point numbers](../../floating-point-rounding/is-float.md)
- [Unit Roundoff](../rounded-summation-error-bound/unit-roundoff.md)

## Proof depends on

- [The standard model for rounding](../../floating-point-rounding/exists-fl-eq-mul-one-add.md)

## Sources

- D. Goldberg, *What Every Computer Scientist Should Know About Floating-Point Arithmetic*, ACM Computing Surveys 23(1) (1991), 5–48, Appendix, proof of Theorem 8, p. 46; Theorem 8, p. 34; Section 1.2, p. 8. Read in the ACM print, <https://www.cs.tufts.edu/comp/40/docs/WhatEveryComputerScientistShouldKnowAboutFloatingPointArithmetic.pdf>, with its published page numbers.
