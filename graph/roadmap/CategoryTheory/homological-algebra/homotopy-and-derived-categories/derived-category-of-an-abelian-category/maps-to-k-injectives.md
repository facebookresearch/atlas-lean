# Derived morphisms into a K-injective complex

Let $\mathcal A$ be an abelian category with a chosen [derived category](derived-category.md)
$D(\mathcal A)$. Write $Q_h:K(\mathcal A)\to D(\mathcal A)$ for localization of the
[homotopy category](../homotopy-category-of-complexes/the-homotopy-category-of-complexes/quotienting-maps-by-homotopy.md) of integer-graded cochain complexes at quasi-isomorphisms.
For a [K-injective complex](../homotopy-category-of-complexes/homotopically-injective-complexes/the-k-injective-condition.md) $I$, write $[I]$ for its image in $K(\mathcal A)$.
For every object $X$ of $K(\mathcal A)$ the following map is bijective:

$$
\operatorname{Hom}_{K(\mathcal A)}(X,[I])\longrightarrow
\operatorname{Hom}_{D(\mathcal A)}(Q_hX,Q_h[I]),\qquad f\longmapsto Q_h(f).
$$

## Sources

- The mathlib Community, *mathlib4*, [`CochainComplex.IsKInjective.Qh_map_bijective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/KInjective.lean#L41 "CochainComplex.IsKInjective.Qh_map_bijective") at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
