# Differentiating Bochner–Riesz means in the radius

For every integer $d\ge 2$, real $\alpha>0$ and complex Schwartz function $f$ on $\mathbb R^d$, the Bochner–Riesz mean has an ordinary radius derivative at every $t>0$ and $x\in\mathbb R^d$. In angular frequency,

$$
t\,\partial_t\mathcal R_t^\alpha f(x)=\mathcal F^{-1}[m_{\alpha,t}\widehat f](x),\qquad
m_{\alpha,t}(\xi)=
\begin{cases}
2\alpha\,\dfrac{|\xi|^2}{t^2}\left(1-\dfrac{|\xi|^2}{t^2}\right)^{\alpha-1},& |\xi|<t,\\
0,& |\xi|\ge t.
\end{cases}
$$

The inverse integral converges absolutely and the derivative is jointly continuous in $(x,t)$ for $t>0$. The value assigned on the sphere does not assert pointwise differentiability of the symbol there.

## Depends on

- [Bochner–Riesz means at variable radius](bochner-riesz-means.md)
- [Derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Angular Fourier integral](fourier-eq-integral.md)
- [Angular inverse Fourier integral](fourier-inv-eq-integral.md)

## Proof depends on

- [Fourier transform on Schwartz space](../fourier-transform-clm.md), with frequency rescaled by $1/(2\pi)$
- [Fubini's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Separate the integrable singularity at the unit sphere from continuity under dilation. Identify increments of the means with integrals of the continuous derivative candidate on compact radius intervals inside $(0,\infty)$.

## Sources

- The differentiation and continuity assertions are derived here. For the starting multiplier only: Sanghyuk Lee, [*Square function estimates for the Bochner-Riesz means*](https://arxiv.org/abs/1708.01084v3), arXiv:1708.01084v3 (2018), §1 (not read; unverified).
