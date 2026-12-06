# Free product of monoids and groups

For a family of monoids $(M_i)_{i\in I}$, their **free product** $\ast_{i\in I}M_i$ is the quotient of the free monoid on the disjoint union of the $M_i$ by the relations identifying each factor's identity with the empty word and replacing two consecutive letters from one factor by their product in that factor.

The canonical maps from the factors have the coproduct universal property: a family of monoid homomorphisms $M_i\to N$ extends uniquely to a homomorphism $\ast_iM_i\to N$. When the factors are groups, this construction is a group and is their free product as groups. The notation $A\ast B$ denotes the two-factor case. Mathlib represents this binary coproduct separately as [`Monoid.Coprod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coprod/Basic.lean#L144 "Monoid.Coprod"), with scoped notation `A ∗ B`; it has the coproduct universal property for those same two factors.

## Notes

**A free product is not a direct product.** Let $A$ and $B$ be nontrivial groups. For nonidentity $a\in A$ and $b\in B$, the reduced words $ab$ and $ba$ differ, but their images in $A\times B$ agree. This rules out the canonical map as an isomorphism. In fact $A\ast B$ is [directly indecomposable](../../finite-simple-groups/composition-series-and-the-holder-program/indecomposable-group.md): it is not isomorphic to *any* direct product of two nontrivial groups.

The key is that every element commuting with $a$ belongs to $A$. Indeed, for $g\notin A$, write $g=uc$, where $c\in A$ is the final $A$-syllable if there is one, and $c=1$ otherwise. The nonempty word $u$ ends in $B$. Then $gag^{-1}=u(cac^{-1})u^{-1}$ is reduced at both joins, so it has length at least three and cannot equal $a$. The same argument works with $A$ and $B$ interchanged.

Now suppose $A\ast B$ is an internal direct product $H\times K$. Both components of each element commute with that element. Thus the components of any $a\in A$ lie in $A$, and those of any $b\in B$ lie in $B$. Choose $a\ne1$ and name the factors so that its $H$-component is nontrivial. The $K$-component of every $b\in B$ commutes with this $H$-component, so belongs to $A\cap B=\{1\}$. Hence $B\subseteq H$. Choosing $b\ne1$ in $B$ now forces the $K$-component of every element of $A$ to be trivial in the same way. Since $A$ and $B$ generate the free product, $H=A\ast B$ and $K=1$.

## Sources

- Mathlib, [`Monoid.CoprodI`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/CoprodI.lean#L97 "Monoid.CoprodI"), with its canonical maps and universal property.
- Frédéric Paulin, *A Topological Introduction to Geometry*, M1 Orsay, 2025–2026, [p. 98, example and footnote 55](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=98) (comparison with the direct product); pp. 100–101 (reduced words). The direct-indecomposability argument above is a consequence of that normal form, not the assertion of the linked Mathlib definition.
