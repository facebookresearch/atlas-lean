# Point-source temperature on the line as a limit of concentrating Duhamel sources

Let $\kappa>0$ and let $G_h(x)=(4\pi h)^{-1/2}e^{-x^2/(4h)}$ for $h>0$ be the heat kernel on the line. Let $j\colon[0,\infty)\to\mathbb R$ be measurable with $|j|\le K$ for some constant $K$. For each $n$ let $\varphi_n\colon\mathbb R\to[0,\infty)$ be integrable with $\int\varphi_n=1$ and $\varphi_n=0$ outside $[-r_n,r_n]$, where $r_n\to0$, and let $f_n(s,y)=j(s)\varphi_n(y)$. Then for every $t>0$ and every $x\in\mathbb R$ the Duhamel integrals with viscosity $\kappa$ converge:

$$
\int_0^t\int_{\mathbb R}G_{\kappa(t-s)}(x-y)\,j(s)\varphi_n(y)\,dy\,ds\ \longrightarrow\ \int_0^tG_{\kappa(t-s)}(x)\,j(s)\,ds ,
$$

and the limit converges absolutely. At the source point $x=0$ the limit is $(4\pi\kappa)^{-1/2}\int_0^t(t-s)^{-1/2}j(s)\,ds$. If $j\ge0$, then for every $t>0$ the limit is largest at $x=0$. The convergence is pointwise in $(t,x)$; no convergence of the sources in a function space is asserted.

## Depends on

- [Heat Duhamel](heat-duhamel.md)
- [Fundamental solution of the heat equation](../heat-equation/heat-kernel.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): $y\mapsto G_h(x-y)$ is continuous, so its average against $\varphi_n$ tends to $G_h(x)$ as the support shrinks.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bounds the average error by the oscillation of $G_h(x-\cdot)$ on $[-r_n,r_n]$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): in $s$, with the integrable majorant $K(4\pi\kappa(t-s))^{-1/2}$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): $\int_0^t(t-s)^{-1/2}ds=2\sqrt t$.

## Expansion

- Formalize the limit, derived here.

## Sources

- Derived here.
