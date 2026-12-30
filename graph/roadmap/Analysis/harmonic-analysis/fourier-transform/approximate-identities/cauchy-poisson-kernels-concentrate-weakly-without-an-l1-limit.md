# Cauchy–Poisson kernels concentrate at the origin against bounded continuous functions but have no L¹ limit

For $h>0$ let $P_h(x)=h/[\pi(x^2+h^2)]$ on $\mathbb R$. Then $P_h>0$ and $\int_{\mathbb R}P_h=1$. For every bounded continuous $\varphi\colon\mathbb R\to\mathbb C$,

$$
\lim_{h\downarrow0}\int_{\mathbb R}P_h(y)\varphi(y)\,dy=\varphi(0).
$$

For every $\varepsilon>0$, $\int_{|y|>\varepsilon}P_h(y)\,dy\to0$ as $h\downarrow0$. There is no $g\in L^1(\mathbb R)$ and no sequence $h_n\downarrow0$ with $\int|P_{h_n}-g|\to0$: the kernels have no $L^1$ limit.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Fourier integral of the reciprocal quadratic](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/semicircle-estimate-and-cauchy-fourier-integral/fourier-integral-of-the-reciprocal-quadratic.md): at $s=0$: $\int dx/(x^2+h^2)=\pi/h$, so $\int P_h=1$.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the linear substitution $y=hz$ in the complex-valued integrals, with $hP_h(hz)=P_1(z)$, and in the tails.
- [Lebesgue measure of a closed interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md): at $[0,0]$: the singleton $\{0\}$ is Lebesgue-null.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): $\varphi(hz)\to\varphi(0)$ and $\mathbf 1_{|z|>\varepsilon/h}\to0$ pointwise, with majorants $\|\varphi\|_\infty P_1$ and $P_1$.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): $|\int(P_{h_n}-g)|\le\int|P_{h_n}-g|$, so $\int g=1$.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): $\int_{|y|>\varepsilon}|g|=0$ forces $g=0$ almost everywhere on $\{|y|>\varepsilon\}$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
