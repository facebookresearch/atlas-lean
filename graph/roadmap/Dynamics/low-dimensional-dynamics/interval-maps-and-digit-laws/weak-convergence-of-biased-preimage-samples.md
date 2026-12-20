# Weak convergence of biased preimage samples

Let $X=\mathbb R/\mathbb Z$, with representatives in $[0,1)$, and fix a real $0<p<1$. For a Borel probability $\eta$ on $X$, let $K_p\eta$ be the law obtained by sampling a preimage under doubling: at $x$, choose $(1+x)/2$ with probability $p$ and $x/2$ with probability $1-p$.

For every such $\eta$, the iterates $K_p^n\eta$ converge weakly to $\nu_p$, the probability with the prescribed dyadic masses. In terms of continuous real functions $g$ on the circle, this means

$$
\lim_{n\to\infty}\int_X g\,d(K_p^n\eta)=\int_X g\,d\nu_p
\qquad\text{for every }g\in C(X,\mathbb R).
$$

## Depends on

- [Integer multiplication and digit cells on the circle](circle-multiplication-and-digit-cells.md)
- [The biased preimage operator](biased-preimage-operator.md)
- [The law with prescribed dyadic masses](law-with-prescribed-dyadic-masses.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Continuous maps](../../../Topology/topological-spaces/continuous-map.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) for real-valued tests.

## Proof depends on

- [Dyadic cells in a weak limit of the samples](dyadic-cells-in-a-weak-limit.md)
- [Weak compactness from tightness](../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md) on the compact circle.
- [Metrizability of the weak topology](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-separable-space-are-metrizable.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=59), École normale supérieure course notes, 20 February 2010 version, E.6.34 A(4–6), pp. 55–56 and solution p. 59; the weak topology and Proposition 4.10, p. 32.
