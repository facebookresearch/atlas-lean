# Edmonds' theorem and the randomized bipartite matching test

Let $G$ be the bipartite graph on two copies of $\{1,\dots,n\}$ given by a relation: $i$ in the first copy is adjacent to $j$ in the second exactly when the relation holds for $(i,j)$. A perfect matching of $G$ is a permutation $\sigma$ of $\{1,\dots,n\}$ with $\sigma(j)$ adjacent to $j$ for every $j$. The Edmonds matrix $E_G$ of $G$ is the $n\times n$ matrix over $\mathbb Z[x_{ij}]$ with entry $x_{ij}$ where $i$ is adjacent to $j$ and $0$ elsewhere.

$\det E_G \ne 0$ as a polynomial if and only if $G$ has a perfect matching. Let $R$ be an integral domain and $T$ a finite subset of $R$. If $G$ has no perfect matching, the determinant is $0$ for every assignment of values in $R$ to the variables. If $G$ has one, the fraction of assignments of values in $T$ to the $n^2$ variables for which the determinant is $0$ is at most $n/|T|$, both sides taken to be $0$ when $T$ is empty; for nonempty $T$ this fraction is the probability for independent uniform values.

## Expansion

Statement prerequisites:

- [The Edmonds matrix of a bipartite graph](edmonds-matrix.md)

## Sources

- J. Edmonds, "Systems of Distinct Representatives and Linear Algebra", Journal of Research of the National Bureau of Standards, Section B 71B(4), 1967.
- J. T. Schwartz, "Fast Probabilistic Algorithms for Verification of Polynomial Identities", Journal of the ACM 27(4), 1980.
- R. Zippel, "Probabilistic Algorithms for Sparse Polynomials", Symbolic and Algebraic Computation (EUROSAM 1979), LNCS 72, Springer, 1979.
- R. Motwani and P. Raghavan, "Randomized Algorithms", Cambridge University Press, 1995.
