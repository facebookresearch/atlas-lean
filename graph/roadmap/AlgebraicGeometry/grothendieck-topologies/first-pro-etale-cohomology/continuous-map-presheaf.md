# The presheaf of continuous maps on schemes

Let $T$ be a topological space. The presheaf $C(-,T)$ on schemes assigns to a scheme $U$ the
set of continuous maps from its underlying topological space $|U|$ to $T$. For a morphism
$f \colon V \to U$, the restriction sends $g \colon |U| \to T$ to $g \circ |f|$, where
$|f| \colon |V| \to |U|$ is the underlying continuous map.

Source: Mathlib, [`AlgebraicGeometry.continuousMapPresheaf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Sites/ConstantSheaf.lean#L43).
