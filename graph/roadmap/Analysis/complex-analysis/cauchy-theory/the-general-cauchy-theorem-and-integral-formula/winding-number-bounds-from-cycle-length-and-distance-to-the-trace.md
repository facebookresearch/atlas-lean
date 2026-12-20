# Winding-number bounds from cycle length and distance to the trace

Let $\Gamma=\sum_{j=1}^k m_j\gamma_j$ be a plane cycle presented by a finite integer combination of closed, regular piecewise $C^1$ paths. Let $T$ be their nonempty trace and let $\ell=\sum_j |m_j|\operatorname{length}(\gamma_j)$. For $p\notin T$, let $d(p,T)=\inf_{z\in T}|z-p|$ and write

$$n(\Gamma;p)=\frac{1}{2\pi i}\sum_{j=1}^k m_j\int_{\gamma_j}\frac{dz}{z-p}.$$

Then $|n(\Gamma;p)|\le \ell/(2\pi d(p,T))$. Moreover, fix $p_0\notin T$ and set $d=d(p_0,T)$. Whenever $|p-p_0|<d/2$,

$$|n(\Gamma;p)-n(\Gamma;p_0)|\le \frac{\ell}{\pi d^2}|p-p_0|.$$

The length counts repeated traversals with absolute multiplicities, while the index uses signed multiplicities.

## Depends on

- [Cauchy-type integral of a continuous density](../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): use density $1$ on each constituent path, then take the signed sum and divide by $2\pi i$.
- [Length of a $C^1$ curve](../../../real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md): sum the integrals of speed along the smooth pieces to obtain each path length.
- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md): take the infimum over the union of the path images.

## Proof depends on

- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): the images of the compact parameter intervals are compact, as is their finite union.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): the distance to $p_0$ attains a strictly positive minimum on the trace. Thus $|z-p|\ge d-|p-p_0|>d/2$ for each $z\in T$ in the second estimate.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bound each path integral by integrating the modulus times the speed, then sum using the absolute multiplicities.
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): the reciprocal kernel has modulus at most $1/d(p,T)$. For the difference of kernels, subtraction gives modulus $|p-p_0|/(|z-p_0||z-p|)$, at most $2|p-p_0|/d^2$. Integrating these bounds against speed and dividing by $2\pi$ gives the two estimates.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=96), v1.10 (November 5, 2026), §4.1.2, proof of Proposition 4.1.3, printed pp. 95–96, especially the two displayed bounds on p. 96. See Definition 4.1.1 (p. 94) for the index and §3.1, Definition 3.1.13 and Proposition 3.1.14 (p. 60) for length and integration on chains.
