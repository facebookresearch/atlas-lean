# Rezk fibrant replacement by functor cores

Let $X$ be a quasicategory and $W$ a simplicial space. Use the adjunction
$p_1^* \dashv i_1^*$ from Joyal simplicial sets to Rezk simplicial spaces:
$(p_1^*X)_{m,n}=X_m$ and $(i_1^*W)_m=W_{m,0}$ for $m,n \ge 0$. Let
$\Gamma(X)_m=J(X^{\Delta[m]})$, the maximal Kan core of the quasicategory
of diagrams in $X$ indexed by the standard simplex $\Delta[m]$.
Its zeroth row $i_1^*\Gamma(X)$ identifies with $X$; its zeroth space is
$J(X)$.

The map $p_1^*X \to \Gamma(X)$ adjoint to the identity of $X$ is a Rezk
weak equivalence with complete Segal space target. Thus it gives a fibrant
replacement in this model. With this choice the derived unit at $X$ is
represented by the identity $X \to i_1^*\Gamma(X)=X$.

## Depends on

- [Mapping into the core diagram of a quasicategory](core-diagram-mapping.md), for the diagram and its zeroth row
- [Segal and complete Segal-space presentations](../../../../../Topology/simplicial-homotopy-theory/development-route/complete-segal-presentations.md), for the adjunction and the Rezk weak class
- [Weak preservation, replacement choices and accessibility](../../../../../Topology/homotopical-algebra/model-category-development/functorial-replacements.md), for fibrant replacement
- [Quasicategory cores, equivalences and lifting](../../../../../Topology/simplicial-homotopy-theory/development-route/quasicategory-core-equivalences.md), for the maximal Kan core
- [Adjunction between functors](../../../../adjunctions-and-kan-extensions/adjunction.md), for the unit and the adjoint of the identity

## Proof depends on

- [Diagram model structures and realization](../../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md), for the Reedy matching maps
- [Enriched and monoidal left Bousfield localization](../../../../../Topology/homotopical-algebra/model-category-development/left-bousfield-localization.md), for the horizontal localization in Theorem 4.5

## Sources

- André Joyal and Myles Tierney, [*Quasi-categories vs Segal spaces*](https://arxiv.org/abs/math/0607820v2), *Contemporary Mathematics* 431 (2007), 277–326. Author version, Proposition 1.16 (p. 6), Theorem 4.5 (p. 23), the construction surrounding Propositions 4.9–4.10 (pp. 24–25), Proposition 4.10 and the proof of Theorem 4.11 (p. 25), including the choice of replacement in the unit.
