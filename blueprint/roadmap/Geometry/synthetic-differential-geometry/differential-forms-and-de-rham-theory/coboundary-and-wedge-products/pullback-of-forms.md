# Pullback of combinatorial forms commutes with the coboundary

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $f:N\to M$ be a map of manifolds and $W$ a KL vector space. Since $f$ preserves the neighbour
relation and affine combinations of mutual neighbours, it maps infinitesimal whiskers, simplices and
parallelepipeda of $N$ to those of $M$, and for a simplicial, whisker or cubical $W$-valued $k$-form
$\omega$ on $M$ the cochain $f^*(\omega)$, given by
$f^*(\omega)(x_0,\dots,x_k)=\omega\bigl(f(x_0),\dots,f(x_k)\bigr)$ and
$f^*(\omega)[x_0,\dots,x_k]=\omega[f(x_0),\dots,f(x_k)]$, is a form of the same kind on $N$. The maps
$f^*$ commute with the coboundaries: $f^*(d\omega)=d(f^*\omega)$ for simplicial forms and
$f^*(\hat d\omega)=\hat d(f^*\omega)$ for cubical forms.

## Depends on

- [Simplicial differential forms](../combinatorial-differential-forms/simplicial-differential-form.md)
- [Whisker differential forms](../combinatorial-differential-forms/whisker-differential-form.md)
- [Cubical differential forms](../combinatorial-differential-forms/cubical-differential-form.md)
- [The simplicial coboundary of cochains](coboundary-of-a-form.md)
- [The cubical coboundary of cochains](cubical-coboundary.md)
- [Properties of the neighbour relations of a manifold](../../synthetic-differential-topology/open-inclusions-and-manifolds/properties-of-the-neighbour-relations.md)
- [Affine combinations of mutual neighbours in a manifold](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/affine-combinations-in-a-manifold.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.1, the contravariant functoriality of simplicial and whisker forms; §3.2, the contravariant dependence of the cochain complexes on $M$. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
