# The biased preimage operator

Let $T(x)=2x\bmod 1$ on $X=\mathbb R/\mathbb Z$. With representatives in $[0,1)$, write the two inverse branches as $u_i(x)=(x+i)/2$ for $i\in\{0,1\}$. Fix a real $0<p<1$ and put $q=1-p$. Sampling a preimage sends a Borel probability $\eta$ on $X$ to

$$
K_p\eta=q(u_0)_*\eta+p(u_1)_*\eta.
$$

In this unfolding of the branch definition, $p$ weights the preimage in $[1/2,1)$ and $q$ the one in $[0,1/2)$. Write $K_p^n$ for $n$ iterations, with $K_p^0$ the identity.

## Depends on

- [Integer multiplication and digit cells on the circle](circle-multiplication-and-digit-cells.md)
- [Borel sets](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Pushforward of a probability measure](../../../Probability/foundations/probability-measures/probability-measure-map.md)

## Proof depends on

None.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=55), École normale supérieure course notes, 20 February 2010 version, E.6.34, pp. 55–56, with the branch weights in A(1–2), p. 58, and B(2–3), p. 59. The notes denote doubling by $f$ and the sampling operator by $T$.
