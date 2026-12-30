# Derived morphisms from a K-projective complex

Let $\mathcal A$ be an abelian category with a chosen [derived category](derived-category.md)
$D(\mathcal A)$. Write $Q_h:K(\mathcal A)\to D(\mathcal A)$ for localization of the
[homotopy category](../homotopy-category-of-complexes/the-homotopy-category-of-complexes/quotienting-maps-by-homotopy.md) of integer-graded cochain complexes at quasi-isomorphisms.
For a [K-projective complex](../homotopy-category-of-complexes/homotopically-projective-complexes/the-k-projective-condition.md) $P$, write $[P]$ for its image in $K(\mathcal A)$.
For every object $Y$ of $K(\mathcal A)$ the following map is bijective:

$$
\operatorname{Hom}_{K(\mathcal A)}([P],Y)\longrightarrow
\operatorname{Hom}_{D(\mathcal A)}(Q_h[P],Q_hY),\qquad f\longmapsto Q_h(f).
$$

## Sources

- The mathlib Community, *mathlib4*, [`CochainComplex.IsKProjective.Qh_map_bijective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/KProjective.lean#L43 "CochainComplex.IsKProjective.Qh_map_bijective") at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
