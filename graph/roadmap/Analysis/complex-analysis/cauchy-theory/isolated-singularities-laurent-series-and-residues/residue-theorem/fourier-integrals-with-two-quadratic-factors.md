# Fourier integrals with two quadratic factors

Let $a,b>0$, set $R_{a,b}(x)=1/((x^2+a^2)(x^2+b^2))$, and use the angular Fourier transform

$$\widehat f(k)=\frac1{2\pi}\int_{\mathbb R} e^{-ikx} f(x)\,dx.$$

Write $q=|k|$ and take $\operatorname{sgn}(0)=0$. If $a\ne b$, the transforms of $R_{a,b}$ and $x\mapsto xR_{a,b}(x)$ are

$$\widehat{R_{a,b}}(k)=\frac{a^{-1}e^{-aq}-b^{-1}e^{-bq}}{2(b^2-a^2)},\qquad \widehat{x R_{a,b}}(k)=-i\,\operatorname{sgn}(k)\frac{e^{-aq}-e^{-bq}}{2(b^2-a^2)}.$$

For the repeated quadratic, $a=b$, the corresponding formulas are

$$\widehat{R_{a,a}}(k)=\frac{1+aq}{4a^3}e^{-aq},\qquad \widehat{x R_{a,a}}(k)=-\frac{ik}{4a}e^{-aq}.$$

All four integrals are absolutely convergent, including at zero frequency.

## Depends on

- [Fourier integral at an inverse continuous character](../../../../harmonic-analysis/continuous-character-fourier-integrals/fourier-integral.md)

## Proof depends on

- [Residue theorem for a simple closed curve](two-pi-i-inv-mul-curve-integral-eq-finsu-2.md)
- [Circle integrals of functions with simple poles](circle-integral-eq-sum-residue-of-simple.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- the Fourier transform of $1/(x^2+a^2)$ for $a>0$ in this normalization (Ivrii, Appendix 5.2.B, Example 5.2.B.1, pp. 193–194);
- the partial-fraction identity $R_{a,b}(x)=\big((x^2+a^2)^{-1}-(x^2+b^2)^{-1}\big)/(b^2-a^2)$ for $a\ne b$;
- the residue of $h(z)/(z-z_0)$ at $z_0$ for $h$ holomorphic near $z_0$;
- the vanishing, as $r\to\infty$, of the integral of $e^{-ikz}g(z)$ over the lower half-circle of radius $r$, for $k>0$ and $|g(z)|=O(|z|^{-2})$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=207), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), problems to §§5.1–5.2, Problem 6(b,c,d,f), printed p. 197, for the four functions; Appendix 5.2.B, Example 5.2.B.1, pp. 193–194, for the normalization of the Fourier transform.



- A. Erdélyi (ed.), W. Magnus, F. Oberhettinger and F. G. Tricomi, *Tables of Integral Transforms*, Vol. I, McGraw–Hill (1954): §1.2(18), p. 9, and §2.2(25), p. 66, for distinct factors; §1.2(28), p. 10, with $m=0,n=1$, and §2.2(35), p. 67, with $n=2$, for a repeated factor. For nonzero frequency $k$, the even transform in this normalization is the tabulated cosine transform at $|k|$ divided by $\pi$; the odd transform is the tabulated sine transform there multiplied by $-i\operatorname{sgn}(k)/\pi$. Absolute integrability gives the values at zero by continuity.
