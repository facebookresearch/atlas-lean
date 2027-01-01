# Perfect uniformity and the second limit term

Fix the data law $P$ on $\mathbb R^n$, the feature dimension $m\ge 2$ and a temperature $\tau>0$. Write $\sigma_{m-1}$ for surface area on $S^{m-1}$ normalized to total mass one. A spherical encoder $f$ is perfectly uniform when $f_*P=\sigma_{m-1}$.

Suppose at least one perfectly uniform encoder exists. Then a measurable encoder $f:\mathbb R^n\to S^{m-1}$ minimizes the second term

$$
B_\tau(f)=\mathbb E_{X\sim P}\left[\log\mathbb E_{Z\sim P}
\exp\left(\frac{\langle f(Z),f(X)\rangle}{\tau}\right)\right]
$$

among all such measurable encoders if and only if $f_*P=\sigma_{m-1}$. Here $Z$ is independent of $X$.

## Expansion

- Separate the existence of a minimizing Borel probability measure in (7) from the first variation argument that its potential (6) is constant almost everywhere for that measure.
- Isolate the uniqueness of the uniform minimizer for the Gaussian energy in (10) and the passage back to realizable feature laws.
- Check the two-point sphere $S^0$ separately before including $m=1$: the kernel criterion in §S-1.1 is formulated for an infinite compact set.

## Depends on

- [Positive pairs and spherical encoders](positive-pairs-and-spherical-encoders.md)
- [Limit of the contrastive loss with many negatives](contrastive-loss-limit.md)
- [Unit sphere](../../../../Geometry/convex-geometry/convex-bodies/ulam-s-floating-body-problem/s.md)
- [Surface measure of the unit sphere as a cone measure](../../../../MeasureTheory/haar-measure/surface-measure-of-the-unit-sphere-as-a-cone-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Uniformity loss from the Gaussian potential](gaussian-uniformity-loss.md) for the Gaussian kernel at $t=1/(2\tau)$.
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md) for weak compactness on the sphere.
- [Probability measures on a Polish space form a Polish space](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)
- Convergence of integrals under varying measures (supplement, Lemma 3).
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Strict Jensen inequality for the moment-generating function](../../../../Probability/moments/moments-and-moment-generating-functions/exp-mul-integral-lt-mgf.md) for the logarithm of the potential, with parameter $1$.
- Uniqueness of the Gaussian energy minimizer (Proposition 1) and rotation invariance of surface area.

## Sources

- T. Wang and P. Isola, [*Understanding contrastive representation learning through alignment and uniformity on the hypersphere*](https://proceedings.mlr.press/v119/wang20k.html), ICML 2020, PMLR 119, §4.1.2, Proposition 1, and §4.2, p. 9933; Theorem 1, (2), item 2, p. 9934; [supplement](https://proceedings.mlr.press/v119/wang20k/wang20k-supp.pdf), §S-1.1, PDF pp. 1-2 (infinite compact set in the definition of strict positive definiteness, Lemmas 1-2 and Proposition 1), and §S-1.2, PDF pp. 2 and 4-7 (Lemma 3 and proof of item 2, (6)-(10)).
