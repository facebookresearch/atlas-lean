# Exact phase separation and equality in the two-component overlap bound

Let $\mathcal H$ be a complex Hilbert space with inner product linear in the
second argument. Let $(\Omega,\mu)$ be a measure space and
$A:\mathcal H\to L^2(\Omega,\mu;\mathbb C)$ a bounded complex-linear map.
For $f_1,f_2\in\mathcal H$ set $f_+=f_1+f_2$ and $f_-=f_1-f_2$. Write
$\|\cdot\|$ for the signal norm and $\|\cdot\|_2$ for the measurement norm.

For any $u,v\in\mathbb C$,

$$
\bigl|\,|u+v|-|u-v|\,\bigr|\le 2\min(|u|,|v|),
$$

with equality exactly when $\operatorname{Im}(\overline u v)=0$. This
includes the case where either number vanishes. The corresponding bound
for the measurement magnitudes is

$$
\bigl\|\,|Af_+|-|Af_-|\,\bigr\|_2
\le 2\bigl\|\min(|Af_1|,|Af_2|)\bigr\|_2.
$$

Equality holds if and only if
$\operatorname{Im}(\overline{Af_1}\,Af_2)=0$ almost everywhere. The minimum
and the equality condition are pointwise on measurable representatives.

The [distance up to phase](phase-retrieval-problem-and-quotient-metric.md)
$d_{\sim}(x,y)=\inf_{z\in\mathbb C,\,|z|=1}\|x-zy\|$ satisfies

$$
\begin{aligned}
d_{\sim}(f_+,f_-)^2
&=2\bigl(\|f_1\|^2+\|f_2\|^2\bigr)\\
&\quad-2\sqrt{\bigl(\|f_1\|^2-\|f_2\|^2\bigr)^2
    +4\bigl(\operatorname{Im}\langle f_1,f_2\rangle\bigr)^2}.
\end{aligned}
$$

In particular, if $\langle f_1,f_2\rangle$ is real, the distance itself is
$2\min(\|f_1\|,\|f_2\|)$. This hypothesis concerns the signals. It does not
impose pointwise phase alignment on their measurements.

## Depends on

- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operator](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), at $p=2$.
- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)

## Proof depends on

- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md), for the triangle inequality.
- [Modulus of a complex number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md), for the scalar equality condition.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md), for the difference of the squared bounds.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), to bound the cross term in the minimization over phases.
- [Parallelogram law](../../hilbert-spaces/inner-product-spaces-and-their-completions/parallelogram-law-for-induced-seminorms.md), for the sum of the squared signal norms.

## Sources

- R. Alaifari, I. Daubechies, P. Grohs and R. Yin, *Stable phase retrieval in infinite dimensions*, Found. Comput. Math. 19 (2019), 869–900, [doi:10.1007/s10208-018-9399-7](https://doi.org/10.1007/s10208-018-9399-7), §§2–3 (not read; unverified), for the instability caused by separate components.
- The form given here and its proof are derived here.
