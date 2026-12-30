# Dyadic cells in a weak limit of the samples

Let $0<p<1$ and let $\eta$ be any Borel probability on $X=\mathbb R/\mathbb Z$. Let $K_p$ sample a preimage under doubling, giving the upper half probability $p$. Suppose a subsequence $K_p^{n_j}\eta$, with strictly increasing nonnegative integers $n_j$, converges weakly to a Borel probability $\rho$ on $X$. Weak convergence here tests integrals of continuous functions on the circle.

For all integers $d\ge1$ and $0\le k<2^d$, with $s(k)$ the number of ones in the binary expansion of $k$,

$$
\rho(\{k/2^d\})=0,\qquad
\rho(I_{k,d})=p^{s(k)}(1-p)^{d-s(k)}.
$$

Here $I_{k,d}=[k/2^d,(k+1)/2^d)$ in the representatives $[0,1)$.

## Depends on

- [Integer multiplication and digit cells on the circle](circle-multiplication-and-digit-cells.md)
- [The biased preimage operator](biased-preimage-operator.md)
- [Binary digit sum](../../../Combinatorics/binomial-coefficients/generalized-binomial-coefficients/digital-binomial-theorem/bin-digit-sum.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Continuous maps](../../../Topology/topological-spaces/continuous-map.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) for the weak convergence tests.

## Proof depends on

- [Dyadic masses after finitely many samples](dyadic-masses-after-inverse-sampling.md), including the two adjacent cells at each finer depth around a dyadic endpoint.
- [Portmanteau lower bound on open sets](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-lower-bound-on-open-sets.md), for neighborhoods of dyadic endpoints and for cell interiors.
- [Portmanteau upper bound on closed sets](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-upper-bound-on-closed-sets.md), for cell closures.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=59), École normale supérieure course notes, 20 February 2010 version, E.6.34 A(4), p. 56 and solution p. 59; §4, p. 32, for the weak topology.
