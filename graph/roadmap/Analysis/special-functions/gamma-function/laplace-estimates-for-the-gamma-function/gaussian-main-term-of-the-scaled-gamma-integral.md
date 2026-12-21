# Gaussian main term of the scaled gamma integral

For $u>0$ set $\Phi(u)=u-1-\log u$. As $t\to+\infty$ through real values, the contribution from $1/2\le u\le 2$ satisfies

$$
\int_{1/2}^{2}e^{-t\Phi(u)}\,\frac{du}{u}
=\sqrt{\frac{2\pi}{t}}\left(1+O(t^{-1/5})\right).
$$

Here $O(t^{-1/5})$ denotes an error bounded in absolute value by $C t^{-1/5}$ for some fixed $C$ and all sufficiently large positive $t$.

## Depends on

- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the displayed integrals use the real parameter.
- [Real logarithm](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): the real logarithm is taken only at positive arguments.
- [Real power of a real number](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): the bases of the real powers are positive.
- [Real square root](../../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md): the leading coefficient uses the nonnegative square root.

## Proof depends on

- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md): center and scale the integration variable by $v=\sqrt{t}(u-1)$.
- [Taylor's theorem with the Lagrange remainder](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): expand the phase at its minimum $u=1$.
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): integrate the quadratic approximation $e^{-v^2/2}$.
- [Standard-normal upper-tail bound](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/gaussian-real-ioi-le-half-exp.md): after normalization, the Gaussian tails beyond the growing central window are negligible.

## Expansion

Attach the uniform central-window estimate and a quadratic lower bound for the phase on both sides of its minimum that justify the complementary Gaussian tail in §17.4, proof of Theorem 39, pp. 68–69.

## Related topics

- [Stirling expansion in a complex sector](../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/singularity-analysis/transfer-theorems/sectorial-stirling-expansion.md): its positive-real specialization gives the full gamma asymptotic, not this estimate on the finite central interval.

## Sources

- Dan Romik, [*Complex Analysis Lecture Notes*](https://danromik.com/resources/teaching/data/uploads/teaching/math205a-2020/complex-analysis-2020.pdf#page=72), MAT 205A, revision of May 14, 2020, §17.4, proof of Theorem 39, estimates on the two parts of the central interval and the resulting main term, printed pp. 68–69.
