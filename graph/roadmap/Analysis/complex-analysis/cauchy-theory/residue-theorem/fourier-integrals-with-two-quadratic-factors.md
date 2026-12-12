# Fourier integrals with two quadratic factors

Let $a,b>0$, set $R_{a,b}(x)=1/((x^2+a^2)(x^2+b^2))$, and use the angular Fourier transform

$$\widehat f(k)=\frac1{2\pi}\int_{\mathbb R} e^{-ikx} f(x)\,dx.$$

Write $q=|k|$ and take $\operatorname{sgn}(0)=0$. If $a\ne b$, the transforms of $R_{a,b}$ and $x\mapsto xR_{a,b}(x)$ are

$$\widehat{R_{a,b}}(k)=\frac{a^{-1}e^{-aq}-b^{-1}e^{-bq}}{2(b^2-a^2)},\qquad \widehat{x R_{a,b}}(k)=-i\,\operatorname{sgn}(k)\frac{e^{-aq}-e^{-bq}}{2(b^2-a^2)}.$$

For the repeated quadratic, $a=b$, the corresponding formulas are

$$\widehat{R_{a,a}}(k)=\frac{1+aq}{4a^3}e^{-aq},\qquad \widehat{x R_{a,a}}(k)=-\frac{ik}{4a}e^{-aq}.$$

All four integrals are absolutely convergent, including at zero frequency.

## Depends on

- [Fourier integral at an inverse continuous character](../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md): the inverse of the character $x\mapsto e^{ikx}$ gives the phase in the displayed definition. The scalar prefactor is $1/(2\pi)$.

## Proof depends on

- [Residue theorem for a simple closed curve](two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): for $a\ne b$ and $k>0$, close the real interval by a lower semicircle. Its length is $\pi r$ and on it $|e^{-ikz}|\le1$; the rational factors are $O(r^{-4})$ and $O(r^{-3})$, respectively. The arc integrals tend to zero. The resulting contour is clockwise, so the normalized integral is $-i$ times the sum of the residues at $-ia,-ib$.
- [Circle integrals of functions with simple poles](circle-integral-eq-sum-residue-of-simple.md): the coefficient of $(z+ia)^{-1}$ for $e^{-ikz}R_{a,b}(z)$ is $e^{-ak}/((-2ia)(b^2-a^2))$; the coefficient at $-ib$ is obtained by exchanging $a,b$. Multiplication by $z$ multiplies those simple-pole coefficients by $-ia$ and $-ib$, respectively. Summing with the contour sign yields the first two formulas for positive frequency. At negative frequency take complex conjugates, since the two input functions are real.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity in $k$ gives the values at zero. To let $b\to a$, both integrands are bounded in modulus for $a/2\le b\le 3a/2$ by $(1+|x|)/((x^2+a^2)(x^2+a^2/4))$, an integrable function. Take the limits of the two divided differences, using $(e^{-bq}/b)^\prime=-e^{-bq}(q/b+1/b^2)$ and $(b^2)^\prime=2b$ with respect to $b$. These give the repeated-factor formulas, also at $k=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=207), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Computing these four transforms is posed as an exercise in the problems to §§5.1–5.2, Problem 6(b,c,d,f), printed p. 197. For the negative-phase contour method and normalization see Appendix 5.2.B, Example 5.2.B.1, pp. 193–194.
