# The spectral object of truncation triangles

Let $\mathcal C$ be a triangulated category with a zero object, preadditive structure and
additive integer shifts. Fix a [t-structure](../aisles-coaisles-and-t-structures/the-data-and-axioms-of-a-t-structure.md)
on $\mathcal C$. Write $\tau_{<b}$ and $\tau_{\ge a}$ for its truncations in degrees below
$b$ and at least $a$, respectively. Allow cuts in $\mathbb Z\cup\{-\infty,+\infty\}$, with
$\tau_{<+\infty}$ and $\tau_{\ge-\infty}$ the identity and the other two infinite truncations zero.

There is a functor from $\mathcal C$ to [spectral objects](../../homological-algebra/spectral-sequences/spectral-objects/spectral-objects-in-a-pretriangulated-category/statement.md)
indexed by these cuts. It assigns to $X$ the intervals
$W_X(a,b)=\tau_{\ge a}\tau_{<b}X$ for $a\le b$, with the canonical maps for increases of
either endpoint. For $a\le b\le c$ its distinguished triangle is

$$
W_X(a,b)\longrightarrow W_X(a,c)\longrightarrow W_X(b,c)
\longrightarrow W_X(a,b)[1].
$$

The connecting map is the truncation boundary at $b$ for $W_X(a,c)$ under the canonical
interval identifications. A morphism $X\to Y$ acts by the two truncations on each interval,
compatibly with the boundaries.

## Sources

- Mathlib, [`CategoryTheory.Triangulated.TStructure.spectralObjectFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/TStructure/SpectralObject.lean#L151).
