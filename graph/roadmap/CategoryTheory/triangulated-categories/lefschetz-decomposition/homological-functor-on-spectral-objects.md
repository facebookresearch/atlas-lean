# Applying a homological functor to spectral objects

Let $I$ be a category and $\mathcal C$ a preadditive pretriangulated category with a zero
object and additive integer shifts. Let $T:\mathcal C\to\mathcal B$ be a
[homological functor](../homological-functors/exactness-after-applying-a-homological-functor.md)
to an abelian category, equipped with a [shift sequence](../shift-sequences-for-a-functor/a-functor-with-a-shift-sequence.md)
$T_n$ for $n\in\mathbb Z$, with coherent comparisons $T_n(X[m])\cong T_{m+n}(X)$ and
$T_0\cong T$.

There is a functor from [spectral objects in $\mathcal C$](../../homological-algebra/spectral-sequences/spectral-objects/spectral-objects-in-a-pretriangulated-category/statement.md)
to [spectral objects in $\mathcal B$](../../homological-algebra/spectral-sequences/spectral-objects/spectral-objects-in-an-abelian-category/statement.md),
both indexed by $I$. For a spectral object $W$ and composable arrows $f,g$ of $I$ in that
order, the resulting long exact sequence has the terms

$$
\cdots\longrightarrow T_n(W(f))\longrightarrow T_n(W(g\circ f))
\longrightarrow T_n(W(g))\longrightarrow T_{n+1}(W(f))\longrightarrow\cdots.
$$

The first two displayed maps are $T_n$ of the interval maps. The third is $T_n$ of the
boundary $W(g)\to W(f)[1]$ followed by the shift comparison. A morphism of spectral objects
acts in degree $n$ by $T_n$ on each component.

## Sources

- Mathlib, [`CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctorFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/SpectralObject.lean#L275).
