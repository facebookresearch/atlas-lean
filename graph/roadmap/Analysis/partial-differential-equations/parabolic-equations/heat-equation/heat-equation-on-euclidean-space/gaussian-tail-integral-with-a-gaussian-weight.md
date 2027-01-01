# Gaussian tail integral against data of Gaussian growth

Let $n \ge 1$ and $c > 0$, and let $p_t(z) = (2 \pi t)^{-n/2} \exp(-|z|^2 / (2t))$ for $t > 0$ and $z \in \mathbb R^n$. Then for all $x \in \mathbb R^n$, $\delta \ge 0$ and $0 < t \le 1/(4c)$

$$
\int_{|x - y| \ge \delta} p_t(x - y)\, e^{c |y|^2 / 2}\, dy \le 2^n \exp\Bigl( c |x|^2 - \frac{\delta^2}{8t} \Bigr) .
$$

In particular, for every bounded set $B \subset \mathbb R^n$ and every $\delta > 0$ the integral tends to $0$ uniformly for $x \in B$ as $t \downarrow 0$.

In terms of the [heat kernel](../heat-kernel.md) $\Phi$ with the time $t/2$, $p_t(z) = \Phi(t/2, z)$.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Euclidean space $\mathbb{R}^n$](../../../../function-spaces/sobolev-embedding-theorem/e.md)

## Proof depends on

- [The heat kernel has total mass one](../integral-heat-kernel.md): with the time $2t$, $\int_{\mathbb R^n}(8\pi t)^{-n/2}e^{-|z|^2/(8t)}\,dz=1$, that is, $\Phi(2t,\cdot)=p_{4t}$ has mass one.
- [The heat kernel is integrable](../integrable-heat-kernel.md): $\Phi(2t,\cdot)$ is integrable on $\mathbb R^n$.
- [Parallelogram law for a seminorm induced by a Hermitian form](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/parallelogram-law-for-induced-seminorms.md): $|a+b|^2+|a-b|^2=2|a|^2+2|b|^2$, so $|y|^2\le2|x|^2+2|x-y|^2$.
- [Invariance of the Bochner integral under $x\mapsto g-x$](../../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/integral-sub-left-eq-self.md): for Lebesgue measure, $\int g(x-y)\,dy=\int g(z)\,dz$; and the translated function $y\mapsto g(x-y)$ of an integrable $g$ is integrable (Mathlib, `MeasureTheory.Integrable.comp_sub_left`).
- Constant factors come out of integrands and integrals (Mathlib, `MeasureTheory.integral_const_mul`).
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- The tail $\{y:|x-y|\ge\delta\}$ is closed, hence measurable (Mathlib, `isClosed_le`, `IsClosed.measurableSet`). Under the measure restricted to it, the continuous, hence measurable, integrand is dominated by the integrable $F$, so it is integrable there (Mathlib, `Continuous.aestronglyMeasurable`, `MeasureTheory.Integrable.mono'`); the integrals over the tail compare (Mathlib, `MeasureTheory.setIntegral_mono_on`), and the integral of the nonnegative $F$ over the tail is at most its integral over $\mathbb R^n$ (Mathlib, `MeasureTheory.setIntegral_le_integral`).
- Powers with a real exponent of positive numbers: $(ab)^r=a^rb^r$, $(a/b)^r=a^r/b^r$, $a^{-r}=1/a^r$ (Mathlib, `Real.mul_rpow`, `Real.div_rpow`, `Real.rpow_neg`), for $(2\pi t)^{-n/2}=4^{n/2}(8\pi t)^{-n/2}$.
- [Real power with a product exponent](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-mul.md) and [real power with a natural exponent](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-nat-cast.md): $4^{n/2}=(2^2)^{n/2}=2^{2\cdot n/2}=2^n$.
- The exponential is monotone and turns sums into products, $1/t\to\infty$ as $t\downarrow0$, and $e^{-s}\to0$ as $s\to\infty$ (Mathlib, `Real.exp_le_exp`, `Real.exp_add`, `tendsto_inv_nhdsGT_zero`, `Real.tendsto_exp_neg_atTop_nhds_zero`); uniform convergence on $B$ means that the distance to the limit is eventually below every $\varepsilon>0$ at all $x\in B$ (Mathlib, `Metric.tendstoUniformlyOn_iff`), which the common majorant, independent of $x$ and tending to $0$, gives.

## Expansion

- Formalize the Gaussian tail bound against data of Gaussian growth.

## Sources

- ATLAS, [Fundamental solution of the heat equation](../heat-kernel.md), for the heat kernel only. The bound is derived here.
