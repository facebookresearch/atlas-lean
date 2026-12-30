# Exact square mean of Stein's radius square function

Let $d\ge 2$ be an integer, $\alpha>0$ real, and $f$ a complex Schwartz function on $\mathbb R^d$. For the square function of the Bochner–Riesz radius derivative, with Lebesgue measure,

$$
\|\mathcal G^\alpha f\|_2^2=
\begin{cases}
\dfrac{\alpha}{2\alpha-1}\,\|f\|_2^2,& \alpha>1/2,\\
+\infty,& 0<\alpha\le 1/2,\ f\ne 0,\\
0,& 0<\alpha\le 1/2,\ f=0.
\end{cases}
$$

## Depends on

- [Stein's radius square function](stein-radius-square-function.md)
- [Extended norm](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-seminorms-and-their-comparison/the-extended-lp-seminorm-of-a-function.md)

## Proof depends on

- [Radius derivative multiplier](bochner-riesz-radius-derivative.md)
- [Plancherel identity](../../time-frequency-representations/plancherel-inner-product-identity.md), rescaled to angular frequency
- [Fourier inversion](../fourier-inv-fourier-eq.md)
- [Fourier transform on Schwartz space](../fourier-transform-clm.md)
- [Fubini's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Tonelli's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Identify the inverse integral in the extended Plancherel equality, including when the symbol times the spectrum is integrable but not square integrable. Then evaluate the radius integral at nonzero frequency and treat the zero function separately.

## Sources

- The exact identity and the divergence assertion are derived here. For the square function only: Sanghyuk Lee, [*Square function estimates for the Bochner-Riesz means*](https://arxiv.org/abs/1708.01084v3), arXiv:1708.01084v3 (2018), §1, discussion of (4) (not read; unverified).
