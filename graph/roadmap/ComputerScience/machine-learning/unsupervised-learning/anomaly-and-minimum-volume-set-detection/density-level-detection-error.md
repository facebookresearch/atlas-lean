# Symmetric difference error for density level detection

Let $Q$ be the data law and $\mu$ the known reference law, both probability measures on a
measurable space $X$. A measurable density $h:X\to[0,\infty)$ satisfies
$Q(A)=\int_A h\,d\mu$ for every measurable $A$. At level $\rho>0$, the normal region is
$\{h>\rho\}$ and the anomalous region is $\{h\le\rho\}$.

From independent observations with common law $Q$, a detector chooses a measurable score
$f:X\to\mathbb R$. Its estimate of the normal region is
$\{f>0\}$, so a zero score counts as anomalous. For any such score the error is

$$
S_{\mu,h,\rho}(f)=\mu\big(\{f>0\}\mathbin{\triangle}\{h>\rho\}\big),
$$

where $\triangle$ denotes symmetric difference.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

None.

## Sources

- I. Steinwart, D. Hush and C. Scovel, [*A classification framework for anomaly detection*](https://jmlr.org/papers/volume6/steinwart05a/steinwart05a.pdf), Journal of Machine Learning Research 6 (2005), §1, p. 212 (anomalies), §2, p. 213 (sampling and error), and §4, p. 221 (score convention).
