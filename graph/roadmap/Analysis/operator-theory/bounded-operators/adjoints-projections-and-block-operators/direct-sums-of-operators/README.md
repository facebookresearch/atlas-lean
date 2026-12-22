# Direct sums of operators

A direct sum acts separately on each coordinate: $(T\oplus S)(x,y)=(Tx,Sy)$. The two-block bounded-operator articles take the maximum norm on the product of two normed spaces. For bounded operators $T$ and $S$ on those spaces, $T\oplus S$ has a bounded inverse exactly when both blocks do. Applying this to $zI-(T\oplus S)$ gives the union of the two block spectra.

For countable orthogonal sums the ambient norm is the Hilbert sum norm, and the operator domain requires square-summable block images. On a countable orthogonal sum, the inverses of the blocks must fit together to give a bounded operator. Let $T_n$ be a bounded linear operator on a nonzero complex Hilbert space $H_n$ for each $n$, with $\sup_n\|T_n\|<\infty$. A number $z\in\mathbb C$ lies in the resolvent set of $\bigoplus_n T_n$ exactly when every $zI-T_n$ has a bounded inverse and the norms of those inverses have a common finite bound. If the blocks are self-adjoint, the norm of each inverse, where it exists, is the reciprocal of the distance from $z$ to that block’s spectrum. The spectrum of the sum is then the **closure** of the union of the block spectra. The article on the countable sum of self-adjoint blocks that need not be bounded uses the Hilbert norm and the square-summable graph domain.

For example, let the $n$th block be multiplication by $1/n$ on $\mathbb C$, for $n\geq 1$. Every block is invertible, but its inverse has norm $n$. Thus zero belongs to the spectrum of the [resulting diagonal operator](../../../integral-and-multiplication/diagonal-operators/spectrum-diagonal-clm.md), though it belongs to none of the block spectra.

- [Composition of direct sum operators is componentwise](prod-map-comp.md)
- [The adjoint of a countable orthogonal sum has the adjoint block domain](adjoint-of-a-countable-orthogonal-sum.md)
- [The supersymmetric Dirac block and the domain of its square](domain-and-square-of-the-supersymmetric-dirac-block.md)
- [Direct sum of identity operators is the identity](prod-map-one.md)
- [Direct sum of zero operators is zero](prod-map-zero.md)
- [Scalar multiplication of a direct sum operator](prod-map-smul.md)
- [Operator norm of a direct sum is the maximum of the norms](norm-prod-map.md)
- [Closedness and operator norm of a countable orthogonal sum](closed-graphs-and-the-norm-of-a-countable-orthogonal-sum.md)
- [Kernel of a direct sum operator](ker-prod-map.md)
- [Range of a direct sum operator](range-prod-map.md)
- [Invertibility of a direct sum operator](is-unit-prod-map-iff.md)
- [Spectrum of a direct sum operator is the union of spectra](spectrum-prod-map.md)
- [Resolvent set of a direct sum operator](resolvent-set-prod-map.md)
- [Resolvent of an orthogonal sum on its block graph domain](resolvent-of-an-orthogonal-sum-on-its-block-graph-domain.md)
- [Compactness of a direct sum operator](is-compact-operator-prod-map-iff.md)
- [Fredholmness of a direct sum operator](is-fredholm-prod-map-iff.md)
- [Essential spectrum of a countable orthogonal sum can exceed the union](essential-spectrum-in-a-countable-operator-sum.md)
- [Fredholm index of a direct sum is additive](index-prod-map.md)

## Sources

E. Otkun Çevik and Z. I. Ismailov, [*Spectrum of the direct sum of operators*](https://arxiv.org/abs/1105.4223), *Electronic Journal of Differential Equations* 2012, no. 210, §2, Theorems 2.1 and 2.3 (boundedness and the common bound for the resolvents). F. Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=81), E.18 on p. 58 and its solution on pp. 81–82 (the self-adjoint distance formula and closure of the union).
