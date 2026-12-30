# A sampled prefix and the starting law

Fix $0<p<1$ and let $\eta$ be any Borel probability on $X=\mathbb R/\mathbb Z$. Write $T$ for doubling and $K_p$ for inverse sampling with upper-branch probability $p$. For integers $d\ge1$ and $0\le k<2^d$ put $I_{k,d}=[k/2^d,(k+1)/2^d)$ and let $s(k)$ be the number of ones in the binary expansion of $k$.

For every Borel $A\subseteq X$, the joint mass after exactly $d$ steps is

$$
(K_p^d\eta)\bigl(I_{k,d}\cap(T^d)^{-1}(A)\bigr)
=p^{s(k)}(1-p)^{d-s(k)}\eta(A).
$$

## Depends on

- [Integer multiplication and digit cells on the circle](circle-multiplication-and-digit-cells.md)
- [The biased preimage operator](biased-preimage-operator.md)
- [Binary digit sum](../../../Combinatorics/binomial-coefficients/generalized-binomial-coefficients/digital-binomial-theorem/bin-digit-sum.md)
- [Borel sets](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Dyadic masses after finitely many samples](dyadic-masses-after-inverse-sampling.md), for the branch calculation at $n=d$.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=59), École normale supérieure course notes, 20 February 2010 version, E.6.34, solution B(3), p. 59, the display for an arbitrary initial measure; A(2), p. 58.
