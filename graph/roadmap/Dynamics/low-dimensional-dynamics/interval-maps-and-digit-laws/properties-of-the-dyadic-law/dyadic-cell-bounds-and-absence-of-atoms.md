# Dyadic cell bounds and absence of atoms

Fix $0<p<1$ and let $\nu_p$ be the probability with prescribed dyadic masses on $X=\mathbb R/\mathbb Z$. Use representatives in $[0,1)$. The deferred target is atomlessness of $\nu_p$, in particular

$$
\nu_p(\{x\})=0\qquad\text{for every }x\in X.
$$

## Expansion

The missing estimate, for all integers $d\ge 1$ and $0\le k<2^d$, is

$$
0<\nu_p(I_{k,d})\le \max\{p,1-p\}^{d},
\qquad I_{k,d}=[k/2^d,(k+1)/2^d).
$$

A separate result is needed for arbitrary atoms: every Borel set of positive mass must contain a Borel subset of strictly smaller positive mass. The [endpoint assertion for a weak limit](../dyadic-cells-in-a-weak-limit.md) concerns only points of the form $k/2^d$. The expansion needs a source or a formal proof for the uniform estimate and for atomlessness, including the role of the decay of $\max\{p,1-p\}^{d}$ as $d\to\infty$.

## Depends on

- [Integer multiplication and digit cells on the circle](../circle-multiplication-and-digit-cells.md)
- [The law with prescribed dyadic masses](../law-with-prescribed-dyadic-masses.md)
- [Borel sets](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Atomless measure](../../../../MeasureTheory/measures/atomless-measures/is-atomless.md)

## Proof depends on

- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Finite additivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)
- [Atomless measures have null singletons](../../../../MeasureTheory/measures/atomless-measures/null-singleton-class.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=59), École normale supérieure course notes, 20 February 2010 version, E.6.34 A(4–5), pp. 55–56 and solution p. 59, for the dyadic masses and the exclusion of atoms at dyadic endpoints only.
