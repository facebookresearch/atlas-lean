# Conjecture

Goldberg's conjecture [OPG-2242]
(http://www.openproblemgarden.org/op/goldbergs_conjecture): every finite multigraph
`G` satisfies `χ'(G) ≤ max {Δ(G) + 1, w(G)}` with
`w(G) = max_{H ⊆ G} ⌈|E(H)| / ⌊|V(H)| / 2⌋⌉`. Encodes clauses (C0)–(C9) above;
`G` is encoded with `Finset`s and endpoint maps permitting parallel edges, with
`G`-well-formedness requiring edge endpoints to lie in `V`, and looplessness
`end₁ e ≠ end₂ e`. This is the Goldberg–Seymour conjecture, proved by
Chen, Jing, and Zang (arXiv:1901.10316).
