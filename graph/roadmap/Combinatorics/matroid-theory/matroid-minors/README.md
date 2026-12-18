# Matroid minors

For matroids $N,M$ on a common ambient type, $N$ is a minor of $M$ if some sets $C,D$ satisfy $N=(M/C)\setminus D$. Here contraction by $C$ treats those elements as already spanned, and deletion of $D$ restricts to the remaining ground set. The definition does not require $C,D$ to be disjoint or contained in the ground set.

## Idea

For a graph, contracting an edge identifies its endpoints whereas deleting it merely removes it. The two matroid operations abstract these different ways to simplify a configuration.

## Statements

- [Contraction followed by deletion](contraction-followed-by-deletion.md) (`Matroid.IsMinor`)
