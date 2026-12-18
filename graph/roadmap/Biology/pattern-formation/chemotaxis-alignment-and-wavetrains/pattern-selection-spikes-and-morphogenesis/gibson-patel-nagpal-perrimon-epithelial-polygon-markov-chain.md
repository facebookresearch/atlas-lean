# Gibson-Patel-Nagpal-Perrimon theorem on the emergent polygon-number distribution of proliferating epithelia

In a Markov model of proliferating epithelia, a dividing $s$-gon gives daughters with $3 + j$ and $s + 1 - j$ sides plus sides gained from neighbouring divisions; the expected side number then converges to six, and the source's computed distribution gives about 29% pentagons, 46% hexagons and 21% heptagons.

Consider a planar trivalent cell sheet without boundary in which every cell divides once per generation. When an $s$-gon ($s \ge 4$) divides, the division plane cuts two of its edges, and the daughters have $3 + j$ and $s + 1 - j$ sides, where $j \in \{1, \dots, s - 3\}$ has a distribution symmetric under $j \mapsto s - 2 - j$ (no triangles form). Each division also adds one side to each of the two neighbours across the cut edges, so during a generation each daughter gains a random number $G \ge 0$ of sides; assume $G$ has mean $1$ and is independent of the mother's side number. Let $s_t$ be the side number of a cell followed along a random lineage.

**Theorem (Gibson–Patel–Nagpal–Perrimon 2006).** Under the hypotheses above $\mathbb{E}[s_{t+1} \mid s_t] = \tfrac{s_t + 4}{2} + 1 = \tfrac{s_t}{2} + 3$, hence for every initial law with finite mean

$$
\mathbb{E}[s_t] = 6 + 2^{-t}\left( \mathbb{E}[s_0] - 6 \right) \to 6 .
$$

The conditional mean follows from the symmetry of the split, since the two daughters have $s + 4$ sides in total before gains. For the specific laws of $j$ and $G$ in the source, its computed side-number distribution after many generations is approximately $0.29$ for pentagons, $0.46$ for hexagons and $0.21$ for heptagons; these values are numerical results of the model, close to frequencies measured in Drosophila, Xenopus and Hydra epithelia.

## Depends on

None.

## Proof depends on

- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Topological division rules and side gains from neighbouring divisions
2. Conditional mean of the side number along a lineage and the tower property
3. Convergence of the expected side number to six and the source's computed distribution

## Sources

- [M. C. Gibson, A. B. Patel, R. Nagpal and N. Perrimon, *The emergence of geometric order in proliferating metazoan epithelia*, Nature 442 (2006), 1038-1041](https://doi.org/10.1038/nature05014)
