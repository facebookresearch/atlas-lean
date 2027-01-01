# Homology isomorphism of a chain homotopy equivalence

Let $K$ and $L$ be homological complexes of the same shape on an index set $I$ in a preadditive category. The shape specifies the allowed differentials, with at most one incoming and one outgoing direction at each index. Fix $i\in I$ at which both complexes have homology. Write $H_i(f)$ for the map on degree-$i$ homology induced by a morphism of complexes $f$.

Let $f:K\to L$ and $g:L\to K$ be morphisms of complexes equipped with homotopies from $g\circ f$ to the identity of $K$ and from $f\circ g$ to the identity of $L$. The [homotopy equivalence](../../homotopy-and-derived-categories/homotopy-category-of-complexes/chain-homotopy-equivalence.md) with these data gives an isomorphism

$$
H_i(K)\xrightarrow{\;H_i(f)\;}H_i(L)
$$

whose inverse is $H_i(g)$. The homotopies are [chain homotopies](homotopic-complex-maps-induce-equal-homology-maps.md) for the given shape.

## Sources

- Mathlib, [`HomotopyEquiv.toHomologyIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Homotopy.lean#L945-L950), with [the ambient category and complexes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Homotopy.lean#L893-L894) and [the homotopy equivalence data](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Homotopy.lean#L734-L750).
