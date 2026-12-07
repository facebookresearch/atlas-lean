# Henkin quantifier

A Henkin quantifier is a triple $Q = (A, E, D)$ of a finite set
$A$ of universal variables, a finite set $E$ of existential variables, disjoint from $A$, and a
dependency relation $D \subseteq A \times E$; an existential variable $y \in E$ depends on a
universal variable $x \in A$ when $(x, y) \in D$. Here $A = \{0, \dots, n_A - 1\}$ and
$E = \{0, \dots, n_E - 1\}$ are kept apart as the types `Fin nA` and `Fin nE`, so the
universal variable $x_{i+1}$ is `i : Fin nA` and the existential variable $y_{j+1}$ is
`j : Fin nE`.
