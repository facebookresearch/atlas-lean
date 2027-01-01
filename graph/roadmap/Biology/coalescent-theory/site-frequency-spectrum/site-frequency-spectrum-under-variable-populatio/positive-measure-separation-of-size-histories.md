# The two histories differ on a set of positive measure

Take $g$ and $0<\varepsilon\le 1/2$ as in the
[coalescent-time perturbation](coalescent-time-perturbation.md). In particular,
$\{u\ge 0:g(u)\ne 0\}$ has positive Lebesgue measure. Write $h_1=1$, $h_2=1+\varepsilon g$,
$U_i(u)=\int_0^u h_i(v)\,dv$ and $R_i=U_i^{-1}$ on $[0,\infty)$ for $i=1,2$.
Then the calendar-time histories $\eta_i=h_i\circ R_i$ satisfy

$$
\lambda\bigl(\{s\ge 0:\eta_1(s)\ne\eta_2(s)\}\bigr)>0,
$$

where $\lambda$ is Lebesgue measure on the real line.

## Depends on

- [Perturbing a constant population size in coalescent time](coalescent-time-perturbation.md)
- [The function $g$ with vanishing Laplace samples](bounded-function-nonzero-on-a-set-of-positive-me.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Bounds and inverse clocks for the two size histories](bounds-and-inverse-for-perturbed-clocks.md)
- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Hausdorff measure bound for a Lipschitz image](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-measure-bound-for-a-lipschitz-image.md)
- [One-dimensional Hausdorff measure on the real line](../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-measure-real.md)

## Sources

- S. Myers, C. Fefferman and N. Patterson, [*Can one learn history from the allelic spectrum?*](https://reich.hms.harvard.edu/sites/reich.hms.harvard.edu/files/inline-files/TPB_Myers_Allelic_Spectrum_2008_0.pdf), Theoretical Population Biology 73 (2008), §3, p. 345, nontriviality condition after eq. (20), and §5, p. 346, for the perturbation and clock, not the measure estimate.
- For transport of the positive-measure difference: Mathlib, `LipschitzOnWith.hausdorffMeasure_image_le` and `MeasureTheory.hausdorffMeasure_real` (linked above), with dimension $1$ and map $R_2$ on the calendar-time difference set.
