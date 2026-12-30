# Local arrows between test objects are isomorphisms

Let $P$ be a property of objects of a category $\mathcal C$. Let $f:X\to Y$ be a morphism with $P(X)$ and $P(Y)$. Then $f$ is local for $P$ if and only if it is an isomorphism.

Here locality means that for every object $Z$ satisfying $P$, the map

$$
\operatorname{Hom}_{\mathcal C}(Y,Z)\longrightarrow\operatorname{Hom}_{\mathcal C}(X,Z),
\qquad g\longmapsto g\circ f
$$

is bijective.

## Sources

- Mathlib, [`CategoryTheory.ObjectProperty.isLocal_iff_isIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Bousfield.lean#L100-L106), with [the definition of locality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Bousfield.lean#L54-L55).
