# Fpqc descent for continuous maps

For every topological space $T$, the [presheaf of continuous maps](continuous-map-presheaf.md)
$C(-,T)$ is a sheaf for the big fpqc topology on schemes. For an fpqc cover
$(U_i \to U)_{i \in I}$, a family of continuous maps $U_i \to T$ whose restrictions agree on
each $U_i \times_U U_j$ is the restriction of a unique continuous map $U \to T$. Here the
maps to $T$ are maps of underlying topological spaces.

Source: Mathlib, [`AlgebraicGeometry.isSheaf_fpqcTopology_continuousMapPresheaf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Sites/ConstantSheaf.lean#L67).
