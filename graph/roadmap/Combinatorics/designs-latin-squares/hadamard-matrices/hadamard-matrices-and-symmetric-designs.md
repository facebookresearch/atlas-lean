# Hadamard matrices and symmetric designs

Let $t\ge 1$ be an integer. Let $N$ be a square integer matrix of order $4t-1$, and let
$I$ and $J$ be the identity and all-ones matrices of that order. Adjoin a first row and column
of ones to $2N-J$, including a one at their intersection, to form $H$.

Then $H$ is a [Hadamard matrix](../../../LinearAlgebra/special-matrices/hadamard-and-complex-hadamard-matrices/hadamard-matrices/is-hadamard-matrix-iff-is-hadamard.md)
of order $4t$ if and only if the following conditions hold:

- Each entry of $N$ is $0$ or $1$.
- Each row of $N$ sums to $2t-1$.
- $NN^T=tI+(t-1)J$.

These are the incidence matrix conditions for a symmetric $2$-$(4t-1,2t-1,t-1)$ design,
with points indexing rows and blocks indexing columns. The case $t=1$ allows singleton blocks.

## Sources

- D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*, Springer, 2004.
- J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, 2nd ed., Cambridge University Press, 2001.
- M. Hall, *Combinatorial Theory*, 2nd ed., Wiley, 1986.
