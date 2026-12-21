# Radial logarithmic integral

**Lemma (Kinnunen, §4.5, proof of Theorem 4.19, Steps 2–3).** For $0<r<1/2$, with $\log$ denoting the natural logarithm, the integral at zero converges and satisfies

$$
-\int_0^r s\log s\,ds=-\frac{r^2}{2}\log r+\frac{r^2}{4}.
$$

Consequently, the integral on the left is at most $C r^2|\log r|$ for a constant $C$ independent of $r$.

The primitive $\frac12 s^2\log s-\frac14 s^2$ of $s\log s$ tends to zero at the lower endpoint. Since $|\log r|>\log 2$, the term $r^2/4$ is bounded by a constant multiple of $r^2|\log r|$.

## Depends on

- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations* (Aalto University, 2025), [§4.5, proof of Theorem 4.19, Step 2](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=114), p. 111 (radius range), and [Step 3, case $n=2$](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=115), p. 112 (primitive, endpoint evaluation, and bound).
