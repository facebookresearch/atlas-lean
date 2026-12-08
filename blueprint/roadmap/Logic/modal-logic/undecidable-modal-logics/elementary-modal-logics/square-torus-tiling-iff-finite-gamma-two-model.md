# Square-torus tilings and finite Γ₂-models

**Lemma (Michaliszyn, Otop and Witkowski).** For every finite domino system $\mathcal D=(D,D_H,D_V)$, there is a positive integer $m$ such that $\mathcal D$ tiles $\mathbb Z_m\times\mathbb Z_m$ if and only if $\tau_2\wedge\lambda^{\mathcal D}$ is globally satisfiable on a nonempty finite Kripke frame satisfying $\Gamma_2$.

## Depends on

- [Domino systems on square tori](square-torus-domino-tiling.md)
- [The universal frame sentence Γ₂](gamma-two-frame-condition.md)
- [The modal grid-label formula τ₂](tau-two-grid-label-formula.md)
- [Modal encoding of domino adjacencies](domino-adjacency-formula.md)
- [Global satisfiability over elementary frame classes](../global-satisfiability-over-elementary-frames.md)

## Proof depends on

None.

## Expansion

For the direction from a tiling, the source starts with the torus grid, labels grid worlds by coordinate residues modulo $3$, adds the worlds in Figure 3, and gives each $B$-labelled world an edge to every world including itself. An expansion spells out the construction with the wraparound label conditions and verifies $\tau_2$, the tile labels, and the frame clauses.

For the converse, the source uses finiteness and transitivity from ramified worlds to obtain a reflexive ramified world among the $B$-labelled worlds. It then removes the $B$, $F$ and $G$ worlds to obtain the finite grid encoding from §3, using equation (2). An expansion isolates the finite reachability and reflexivity argument, the properties inherited by the restriction, and the finite-model-to-torus implication cited at the end of §3.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, *GandALF 2012*, EPTCS 96 (2012), 141–154, <https://doi.org/10.4204/EPTCS.96.11>: §5.2, Lemma 9 (pp. 150–152), Figure 3 (p. 151) and equation (2) (p. 152); §3 (p. 146, finite-grid correspondence in the closing paragraph).
