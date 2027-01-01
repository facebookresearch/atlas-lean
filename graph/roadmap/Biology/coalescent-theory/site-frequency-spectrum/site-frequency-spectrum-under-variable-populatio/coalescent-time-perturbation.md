# Perturbing a constant population size in coalescent time

Take a [bounded perturbation with vanishing Laplace samples](bounded-function-nonzero-on-a-set-of-positive-me.md):
a measurable function $g:[0,\infty)\to\mathbb R$ with $|g(u)|\le 1$ everywhere,
nonzero on a set of positive Lebesgue measure, such that for every integer $m\ge 2$,

$$
\int_0^\infty e^{-\binom{m}{2}u}g(u)\,du=0.
$$

Fix a real $0<\varepsilon\le 1/2$. In coalescent time $u\ge 0$, use the two size functions

$$
h_1(u)=1,\qquad h_2(u)=1+\varepsilon g(u).
$$

For $i=1,2$ define the corresponding calendar time by the Lebesgue integral

$$
U_i(u)=\int_0^u h_i(v)\,dv.
$$

When $U_i$ is a bijection of $[0,\infty)$ onto itself, write $R_i=U_i^{-1}$ and define the
size at calendar time $s\ge 0$ by $\eta_i(s)=h_i(R_i(s))$.

For the application to [non-identifiability of general histories](exists-ne-ae-first-coal-mean-eq.md),
see the [bounds and inverse clocks](bounds-and-inverse-for-perturbed-clocks.md),
[separation in calendar time](positive-measure-separation-of-size-histories.md) and
[equality of first-coalescence means](equal-coalescence-means-after-perturbation.md).

## Depends on

- [A bounded function whose Laplace transform vanishes at every binomial coefficient](bounded-function-nonzero-on-a-set-of-positive-me.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Lebesgue integral of a real function](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

No proof is required for this definition.

## Sources

- S. Myers, C. Fefferman and N. Patterson, [*Can one learn history from the allelic spectrum?*](https://reich.hms.harvard.edu/sites/reich.hms.harvard.edu/files/inline-files/TPB_Myers_Allelic_Spectrum_2008_0.pdf), Theoretical Population Biology 73 (2008), §2, eq. (2), §3, eq. (20) and the paragraph following it, and §5, p. 346, the inverse clock after eq. (24). The rate index in eq. (2) is $m-2$ here. The unit bound on $g$ and the range of $\varepsilon$ fix the normalization here.
