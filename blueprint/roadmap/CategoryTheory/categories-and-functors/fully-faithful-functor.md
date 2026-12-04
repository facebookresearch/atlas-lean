# Fully faithful functor

Let $F:\mathcal C\to\mathcal D$ be a functor. A **fully faithful structure** on $F$ specifies,
for all objects $X,Y$ of $\mathcal C$, an inverse

$$
\operatorname{Hom}_{\mathcal D}(FX,FY)\longrightarrow\operatorname{Hom}_{\mathcal C}(X,Y)
$$

to the morphism map of $F$. It is a two-sided inverse: applying $F$ after it returns every
morphism $FX\to FY$, and applying it after $F$ returns every morphism $X\to Y$.

Mathlib's `Functor.FullyFaithful` is this data of a chosen preimage function, not a separate
proposition. Its existence is equivalent to $F$ being both full and faithful.

## Sources

- Mathlib, [`CategoryTheory.Functor.FullyFaithful`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L128 "CategoryTheory.Functor.FullyFaithful"),
  `Mathlib.CategoryTheory.Functor.FullyFaithful`, at the pinned revision.
