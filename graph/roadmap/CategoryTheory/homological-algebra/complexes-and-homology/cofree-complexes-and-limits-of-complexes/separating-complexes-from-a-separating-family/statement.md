# Separating complexes from a separating family — statement

Let $C$ have a zero object and zero morphisms, and let $c$ be a complex shape with no edge from a degree to itself. Suppose a family of objects $(X_a)_{a\in A}$ separates parallel arrows in $C$: precomposing with all maps from the $X_a$ detects equality. For every $a$ and degree $i$, take the complex corepresenting $K\mapsto\operatorname{Hom}_C(X_a,K_i)$, where $K_i$ is the term at $i$. These complexes form a separating family for chain maps of shape $c$.

Source: Mathlib, [`HomologicalComplex.isSeparating_separatingFamily`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Generator/HomologicalComplex.lean#L46 "HomologicalComplex.isSeparating_separatingFamily").
