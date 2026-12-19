# Successive tile rows trace a Turing machine computation

Use the machine and tiles of [Tile rules for a Turing machine computation](machine-row-tiles.md). Assume that no transition enters the start state $q_0$ and the machine never moves left from its first tape cell.

For an integer $s\ge 0$, take $s+1$ rows of equal positive interior width, numbered $0,\ldots,s$ from bottom to top. Each row satisfies the horizontal rules and every pair of consecutive rows satisfies the vertical rules. Row $0$ has exactly one head tile, in the first interior column, of the form $[a,q_0,l]$ for a tape symbol $a$.

Then every row has exactly one head tile. Read each interior tile's tape symbol, extend the resulting word to the right with blanks, and take the position and state from the head tile. The configurations so obtained, in row order, form a single legal computation of $s$ steps starting with the tape of row $0$. In particular, for each $0\le j\le s$ the configuration in row $j$ is the one reached after $j$ steps of that computation.

## Depends on

- [Tile rules for a Turing machine computation](machine-row-tiles.md)

## Proof depends on

- [Matching head and departure tiles in a machine row](machine-row-pairing.md)

## Sources

- D. Gottesman and S. Irani, [The Quantum and Classical Complexity of Translationally-Invariant Tiling and Hamiltonian Problems](https://theoryofcomputing.org/articles/v009a002/v009a002.pdf), *Theory of Computing* 9(2) (2013), §3, proof of Theorem 2.2, pp. 44-46: upward time direction, Table 3, and the single-head simulation argument on p. 46.
