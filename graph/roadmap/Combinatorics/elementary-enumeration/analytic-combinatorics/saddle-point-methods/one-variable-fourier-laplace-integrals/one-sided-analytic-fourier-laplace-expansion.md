# One-sided Fourier–Laplace expansion at an analytic finite-order saddle

Let $U\subseteq\mathbb C$ be an open neighbourhood of $0$ and let $A,\phi$ be holomorphic on $U$ with Taylor series $A(z)=\sum_{j\ge0}b_jz^j$ and $\phi(z)=\sum_{j\ge0}c_jz^j$ at $0$. Let $k\ge2$ and $\ell\ge0$ be integers with $c_j=0$ for $j<k$, $c_k\ne0$, $b_j=0$ for $j<\ell$ and $b_\ell\ne0$. Let $\varepsilon>0$ and let $\gamma:[-\varepsilon,\varepsilon]\to U$ be infinitely differentiable with $\gamma(0)=0$, $v=\gamma'(0)\ne0$, and $\operatorname{Re}\phi(\gamma(t))>0$ for every $t\ne0$. Write $\gamma_+$ for the restriction of $\gamma$ to $[0,\varepsilon]$.

Then $\operatorname{Re}(c_kv^k)\ge0$, so the principal $k$-th root $\rho$ of $c_kv^k$ (the root with argument in $[-\pi/(2k),\pi/(2k)]$) is defined; put $\eta=\rho/v$, a $k$-th root of $c_k$ fixed by the direction of $\gamma$. Let $a_j$ be the coefficients obtained from $k$, $(c_j)$ and $(b_j)$ by the formal construction on [Laplace expansion at a finite-order minimum of a smooth real phase](real-laplace-expansion-at-a-finite-order-minimum.md) (so $a_\ell=b_\ell$ and $a_{\ell+1}=b_{\ell+1}-\frac{\ell+2}{k}\frac{c_{k+1}}{c_k}b_\ell$), and $C(k,j)=\Gamma\big((1+j)/k\big)/k$. For every integer $M>\ell$, as the real parameter $\lambda\to+\infty$,

$$\int_{\gamma_+} A(z)\,e^{-\lambda\phi(z)}\,dz=\sum_{j=\ell}^{M-1}a_j\,C(k,j)\,\big(\eta\,\lambda^{1/k}\big)^{-(1+j)}+O\!\left(\lambda^{-(1+M)/k}\right),$$

with $\lambda^{1/k}>0$. In the notation of the cited source, $(c_k\lambda)^{1/k}$ stands for $\eta\lambda^{1/k}$.

## Depends on

- [Laplace expansion at a finite-order minimum of a smooth real phase](real-laplace-expansion-at-a-finite-order-minimum.md)

## Proof depends on

- [Laplace expansion at a finite-order minimum of a smooth real phase](real-laplace-expansion-at-a-finite-order-minimum.md)
- [Laplace expansion with a monomial phase](monomial-phase-laplace-expansion.md)
- [Local normal form](../../../../../Analysis/complex-analysis/cauchy-theory/zeros-isolated-singularities-and-laurent-series/local-normal-form-of-holomorphic-functions/exists-eq-add-pow-of-analytic-order-at-e.md)
- [Change of variables in a complex line integral](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md)
- [Fundamental theorem of contour integration](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, Ch. 4, Theorem 4.1, hypotheses, (4.1) and parts (i)–(ii), printed pp. 105–106; §4.2, Step 1 (principal root, the change of variables (4.12)–(4.13) and the straightened contour), printed pp. 114–116. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
