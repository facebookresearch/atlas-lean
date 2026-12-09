# Diameter of the $3 \times 3 \times 3$ Rubik's cube group in the half-turn metric

The undirected Cayley graph of the $3 \times 3 \times 3$ Rubik's cube group $G_{\mathrm{Rubik}}$ with respect to the $18$ non-identity face turns (the half-turn metric) has exact diameter $20$.

Let $S_{\mathrm{HTM}} = \{X, X^{-1}, X^2 : X \in \{U, D, L, R, F, B\}\} \subseteq G_{\mathrm{Rubik}} \setminus \{1\}$ be the symmetric generating set of $18$ non-identity single-face turns (quarter turns and half turns). Then the diameter of the $18$-regular Cayley graph $\mathrm{Cay}(G_{\mathrm{Rubik}}, S_{\mathrm{HTM}})$ is exactly

$$\mathrm{diam}\bigl(\mathrm{Cay}(G_{\mathrm{Rubik}}, S_{\mathrm{HTM}})\bigr) = 20.$$

The lower bound $20$ is witnessed explicitly by the *superflip* position (all $8$ corners solved, all $12$ edges in place and flipped), proved by Reid to require at least $20$ half-turn moves; the matching upper bound $20$ was proved by Rokicki, Kociemba, Davidson, and Dethridge by partitioning $G_{\mathrm{Rubik}}$ into cosets of the Kociemba subgroup $H = \langle U, D, R^2, L^2, F^2, B^2 \rangle$ and certifying every coset representative modulo cube symmetries.

## Depends on

- [Rubik's cube group](rubiks-cube-group.md)
- [Regular Cayley graph](../../../Probability/random-walks/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)

## Proof depends on

- [Rubik's cube group](rubiks-cube-group.md)
- [Structure and exact order of the $3 \times 3 \times 3$ Rubik's cube group](rubiks-cube-group-structure-and-order.md)
- [Regular Cayley graph](../../../Probability/random-walks/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)

## Expansion

Decompose into: (1) Reid's lower-bound certificate proving $d_{\mathrm{HTM}}(1, \text{superflip}) = 20$, (2) structure of Kociemba's subgroup $H = \langle U, D, R^2, L^2, F^2, B^2 \rangle$ of index $2{,}217{,}093{,}120$ and reduction by the $48$-element cube symmetry group to $55{,}882{,}296$ cosets (and $29{,}400$ symmetry-reduced edge-orientation/slice classes), and (3) certified bounded-depth set-solving verification showing every element of every coset has half-turn word length at most $20$.

## Sources

- T. Rokicki, H. Kociemba, M. Davidson, and J. Dethridge, *The diameter of the Rubik's cube group is twenty*, SIAM Rev. 56(4) (2014), 645–670, Theorem 1.1, [DOI: 10.1137/140973499](https://doi.org/10.1137/140973499).
