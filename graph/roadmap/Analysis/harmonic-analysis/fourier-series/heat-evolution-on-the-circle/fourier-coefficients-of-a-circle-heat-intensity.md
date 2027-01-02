# Fourier coefficients of a circle heat intensity

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$ with probability measure $d\mu=dx/(2\pi)$, let $\kappa>0$, and for $f\in L^2(\mu;\mathbb C)$ let $a_n=\int_{\mathbb T}f(x)e^{-inx}\,d\mu(x)$, $n\in\mathbb Z$. For every $t>0$ and $k\in\mathbb Z$, the intensity $I_t(x)=|u_f(t,x)|^2$ of the continuous heat profile $u_f(t,x)=\sum_na_ne^{-\kappa n^2t}e^{inx}$ has $k$-th Fourier coefficient

$$\int_{\mathbb T}I_t(x)e^{-ikx}\,d\mu(x)=\sum_{n-m=k}a_n\overline{a_m}\,e^{-\kappa(n^2+m^2)t},$$

the sum over all pairs $(n,m)\in\mathbb Z^2$ with $n-m=k$ converging absolutely.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Circle heat profiles and their intensities at positive times extend to entire functions](entire-extension-of-circle-heat-profiles.md): the profile $u_f(t,\cdot)$.

## Proof depends on

- [Parseval's identity on the circle](../convergence-of-fourier-series/parseval-identity-on-the-circle.md): $|a_n|\le\|f\|_2$, so $b_n=a_ne^{-\kappa n^2t}$ is absolutely summable.
- [Summable exp neg mul sq](../../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/summable-exp-neg-mul-sq.md)
- [Orthonormality of the circle characters](../fourier-basis-of-the-circle/orthonormal.md): with $T=2\pi$, $\int e^{i(n-m-k)x}\,d\mu=1$ if $n-m=k$ and $0$ otherwise.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): integrating the absolutely and uniformly convergent double series $\sum_{n,m}b_n\overline{b_m}e^{i(n-m)x}$ term by term.
- [The Weierstrass bound for an indexed family](../../../sequences-and-series/convergence/uniform-convergence/uniform-convergence-from-a-summable-majorant/the-weierstrass-bound-for-an-indexed-family.md): the family $b_n\overline{b_m}e^{i(n-m)x}$, indexed by $\mathbb Z^2$, is bounded by the summable $|b_n||b_m|$.
- Products and rearrangements of absolutely convergent series (plain text).

## Expansion

- Formalize the Fourier coefficients of a circle heat intensity.

## Sources

- The result is derived here.
