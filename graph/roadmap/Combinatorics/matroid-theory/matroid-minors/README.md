# Matroid minors

For matroids $N,M$ on a common ambient type, $N$ is a minor of $M$ if and only if some sets $C,D$ satisfy $N=(M/C)\setminus D$. Here contraction by $C$ treats those elements as already spanned, and deletion of $D$ restricts to the remaining ground set. The definition does not require $C,D$ to be disjoint or contained in the ground set. Taking both empty gives $M$ itself.

## Idea

For a non-loop edge of a graph, contraction identifies its endpoints and removes the edge. Deletion removes the edge but keeps its endpoints distinct. The two matroid operations abstract these different ways to simplify a configuration.

## Statements

- [Contraction followed by deletion](contraction-followed-by-deletion.md) (`Matroid.IsMinor`)
