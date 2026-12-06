# Adjoint triple

Let $\mathcal C$ and $\mathcal D$ be categories. An **adjoint triple**
$F\dashv G\dashv H$ consists of functors
$F,H:\mathcal C\to\mathcal D$ and $G:\mathcal D\to\mathcal C$, together with specified
adjunctions

$$
F\dashv G\qquad\text{and}\qquad G\dashv H.
$$

The two adjunctions, with their units, counits and triangle identities, are part of the data.
No functor in the triple is assumed to be full and faithful, and no limit, colimit or
cartesian-closure hypothesis is imposed.

## Sources

- Mathlib, [`CategoryTheory.Adjunction.Triple`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Triple.lean#L57 "CategoryTheory.Adjunction.Triple"),
  `Mathlib.CategoryTheory.Adjunction.Triple`, at the pinned revision.
