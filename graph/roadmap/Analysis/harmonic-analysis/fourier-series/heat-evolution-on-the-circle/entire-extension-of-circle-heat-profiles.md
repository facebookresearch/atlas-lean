# Circle heat profiles and their intensities at positive times extend to entire functions

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$ with probability measure $d\mu=dx/(2\pi)$, let $\kappa>0$, and for $f\in L^2(\mu;\mathbb C)$ let $a_n=\int_{\mathbb T}f(x)e^{-inx}\,d\mu(x)$, $n\in\mathbb Z$. For every $t>0$ the series

$$U_t(z)=\sum_{n\in\mathbb Z}a_ne^{-\kappa n^2t}e^{inz},\qquad z\in\mathbb C,$$

converges absolutely and uniformly on every horizontal strip $|\operatorname{Im}z|\le R$, so $U_t$ is an entire function; its restriction to real $z=x$ is the $2\pi$-periodic continuous function $u_f(t,x)=\sum_na_ne^{-\kappa n^2t}e^{inx}$. The function $z\mapsto U_t(z)\overline{U_t(\bar z)}$ is also entire, and at real $x$ it equals the intensity $|u_f(t,x)|^2$.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the complex exponential.

## Proof depends on

- [Parseval's identity on the circle](../convergence-of-fourier-series/parseval-identity-on-the-circle.md): $|a_n|\le\|f\|_2$.
- [Modulus of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): $|e^{inz}|=e^{-n\operatorname{Im}z}\le e^{|n|R}$ on the strip.
- [Summable exp neg mul sq](../../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/summable-exp-neg-mul-sq.md): $\sum_ne^{-\kappa n^2t/2}<\infty$, which dominates $\sum_ne^{-\kappa n^2t+|n|R}$ up to a constant.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md) and [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): each $z\mapsto e^{inz}$, and $z\mapsto\overline{U_t(\bar z)}=\sum_n\overline{a_n}e^{-\kappa n^2t}e^{-inz}$ term by term, are entire.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md)
- [Product rule for holomorphic functions](../../../calculus-in-normed-spaces/frechet-derivatives/product-rule-holomorphic.md): the product $U_t(z)\overline{U_t(\bar z)}$ is entire.
- The bound $e^{-\kappa n^2t+|n|R}\le C_{t,R}\,e^{-\kappa n^2t/2}$ (plain text).

## Expansion

- Formalize the entire extension of circle heat profiles and of their intensities.

## Sources

- The result is derived here.
