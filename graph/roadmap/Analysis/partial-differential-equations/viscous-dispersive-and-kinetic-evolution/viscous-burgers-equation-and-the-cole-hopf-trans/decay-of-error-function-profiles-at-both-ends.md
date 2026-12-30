# An error-function profile $\phi_D$ with $|D|\ge1$ tends to zero at both ends of the line exactly when $|D|>1$

Write $\operatorname{erf}(z)=2\pi^{-1/2}\int_0^ze^{-v^2}\,dv=1-\operatorname{erfc}(z)$ for real $z$, and for real $D$ with $|D|\ge1$ put

$$
\phi_D(\xi)=-\frac{2e^{-\xi^2/4}}{\sqrt\pi\,[D+\operatorname{erf}(\xi/2)]}\qquad(\xi\in\mathbb R).
$$

Since $-1<\operatorname{erf}<1$ on $\mathbb R$, the denominator never vanishes when $|D|\ge1$.

**Lemma.**

1. If $|D|>1$, then $\phi_D(\xi)\to0$ as $\xi\to+\infty$ and as $\xi\to-\infty$.
2. If $D=1$, then $|\phi_1(\xi)|\to+\infty$ as $\xi\to-\infty$; if $D=-1$, then $|\phi_{-1}(\xi)|\to+\infty$ as $\xi\to+\infty$.

## Depends on

- [Complementary error function](../../parabolic-equations/heat-equation/fick-diffusion/erfc.md), for $\operatorname{erf}=1-\operatorname{erfc}$.

## Proof depends on

- [The complementary error function vanishes at infinity](../../parabolic-equations/heat-equation/fick-diffusion/erfc-tendsto-at-top.md), for $\operatorname{erf}(z)\to1$ as $z\to+\infty$.
- $\operatorname{erf}$ is odd (plain text).
- [Tail integral form of the complementary error function](../../parabolic-equations/heat-equation/fick-diffusion/erfc-tail.md), for $\operatorname{erfc}(s)=\frac2{\sqrt\pi}\int_s^\infty e^{-v^2}\,dv$ when $s\ge0$.
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md), for comparing the tail integral with that of $(v/s)e^{-v^2}$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for the integral of $(v/s)e^{-v^2}$ through its antiderivative $-e^{-v^2}/(2s)$.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
