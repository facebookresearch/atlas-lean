# Adjoint quadruple

Let $\mathcal C$ and $\mathcal D$ be categories. An **adjoint quadruple**
$L\dashv F\dashv G\dashv R$ consists of functors
$L,G:\mathcal C\to\mathcal D$ and $F,R:\mathcal D\to\mathcal C$, together with specified
adjunctions

$$
L\dashv F,\qquad F\dashv G,\qquad G\dashv R.
$$

The three adjunctions are part of the data. The left and right triples are
$L\dashv F\dashv G$ and $F\dashv G\dashv R$. No full faithfulness, finite-product preservation or
cartesian-closure hypothesis is part of the structure.

## Sources

- Mathlib, [`CategoryTheory.Adjunction.Quadruple`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Quadruple.lean#L45 "CategoryTheory.Adjunction.Quadruple"),
  `Mathlib.CategoryTheory.Adjunction.Quadruple`, at the pinned revision.
