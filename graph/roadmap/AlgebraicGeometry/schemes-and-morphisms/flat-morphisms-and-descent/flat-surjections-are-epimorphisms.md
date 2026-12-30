# Flat surjections of schemes are epimorphisms

Let $f \colon X \to Y$ be a flat morphism of schemes that is surjective on points. Then $f$ is
an epimorphism: for every scheme $Z$ and all morphisms $g,h \colon Y \to Z$, the equality
$g \circ f = h \circ f$ implies $g = h$.

Source: Mathlib, [`AlgebraicGeometry.Flat.epi_of_flat_of_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Flat.lean#L154 "AlgebraicGeometry.Flat.epi_of_flat_of_surjective").
