# The zeroth-row counit for a complete Segal space

Let $W$ be a complete Segal space in Rezk's model. Write $W_{m,n}$ with
$m$ the category direction and $n$ the space direction. The right adjoint
$i_1^*$ takes $W$ to the simplicial set $W_{\bullet,0}$, and its left adjoint
$p_1^*$ repeats a simplicial set constantly in the space direction.

The counit $p_1^* i_1^* W \to W$ is a Rezk weak equivalence. More precisely,
for every $n \ge 0$ its row map

$$
W_{\bullet,0} \longrightarrow W_{\bullet,n}
$$

is induced by the unique map $[n] \to [0]$ in the simplex category and is
a weak categorical equivalence in the Joyal model. This test varies the second
index, not the first.

## Depends on

- [Segal and complete Segal-space presentations](../../../../../Topology/simplicial-homotopy-theory/development-route/complete-segal-presentations.md), for the two models and the zeroth-row adjunction
- [Adjunction between functors](../../../../adjunctions-and-kan-extensions/adjunction.md), for its counit

## Proof depends on

- [Diagram model structures and realization](../../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md), for the horizontal Reedy structure
- [Enriched and monoidal left Bousfield localization](../../../../../Topology/homotopical-algebra/model-category-development/left-bousfield-localization.md), for passage from row equivalences to localized weak equivalences

## Sources

- André Joyal and Myles Tierney, [*Quasi-categories vs Segal spaces*](https://arxiv.org/abs/math/0607820v2), *Contemporary Mathematics* 431 (2007), 277–326. Author version, §2 (pp. 8–9) for the coordinates, Proposition 4.4 and Theorem 4.5 (pp. 22–23) for categorical constancy and localization, and the proof of Proposition 4.7 (p. 24) for the counit and its individual rows.
