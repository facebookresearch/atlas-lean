# A modulus of continuity bound for inverse sampling

Let $X=\mathbb R/\mathbb Z$ and fix $0<p<1$. Let $K_p$ sample a preimage under doubling with probability $p$ for the upper half and let $\nu_p$ have the prescribed dyadic masses. For a continuous real function $g$ on $X$ and $r\ge0$, write

$$
\omega_g(r)=\sup\{|g(x)-g(y)|:x,y\in X,\ d_X(x,y)\le r\},
$$

where $d_X(x,y)=\min\{|x-y|,1-|x-y|\}$ in the representatives $[0,1)$. The deferred target for every Borel probability $\eta$ on $X$, every such $g$ and every integer $n\ge0$ is

$$
\left|\int_X g\,d(K_p^n\eta)-\int_X g\,d\nu_p\right|
\le \omega_g(2^{-n}).
$$

## Expansion

The missing comparison concerns two probabilities agreeing on each half-open cell of the same dyadic partition. It must bound the difference of their integrals by the largest oscillation of the test function on a single cell, with coefficient one. The comparison and the estimate at depth $n$ need a source or a formal proof. [Weak convergence](../weak-convergence-of-biased-preimage-samples.md) does not specify this rate.

## Depends on

- [Integer multiplication and digit cells on the circle](../circle-multiplication-and-digit-cells.md)
- [The biased preimage operator](../biased-preimage-operator.md)
- [The law with prescribed dyadic masses](../law-with-prescribed-dyadic-masses.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Continuous maps](../../../../Topology/topological-spaces/continuous-map.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Dyadic masses after finitely many samples](../dyadic-masses-after-inverse-sampling.md) at depth $n$.
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=58), École normale supérieure course notes, 20 February 2010 version, E.6.34 A(2–6), pp. 55–56 and solutions pp. 58–59, for the finite-time masses and weak convergence, not the modulus bound.
