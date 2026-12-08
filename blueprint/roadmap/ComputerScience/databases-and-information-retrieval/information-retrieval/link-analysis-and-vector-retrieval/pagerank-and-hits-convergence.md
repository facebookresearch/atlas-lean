# PageRank uniqueness, convergence and HITS

With teleportation damping $\alpha \in (0, 1)$, the PageRank Markov chain is irreducible and aperiodic with a unique stationary vector to which power iteration converges at rate $\alpha^k$, while HITS converges to principal singular vectors of the adjacency matrix.

## Expansion

Break into construction of the stochastic Google matrix with dangling-node handling and damping $\alpha$, Perron–Frobenius uniqueness of the PageRank vector, subdominant eigenvalue bound $|\lambda_2| \le \alpha$, and Kleinberg's HITS hub/authority iteration.

## Sources

- Christopher D. Manning, Prabhakar Raghavan, and Hinrich Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, Chapter 21.
- Amy N. Langville and Carl D. Meyer, *Google's PageRank and Beyond: The Science of Search Engine Rankings*, Princeton University Press, 2006.
