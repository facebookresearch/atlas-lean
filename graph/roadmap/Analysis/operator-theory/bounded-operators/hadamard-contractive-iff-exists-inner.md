# Finite Schur multiplier factorization

Entrywise multiplication by $S$ is contractive
in the Euclidean operator norm exactly when $S_{ij}=\langle u_i,v_j\rangle$ for two families
of vectors of length at most one. The realizing space has one coordinate per row and per column.

## Sources

- E. Christensen, *The Schur multiplier norm and its dual norm*, preprint, [arXiv:2505.24670v1, Theorem 1.2, pp. 2–3](https://arxiv.org/pdf/2505.24670v1#page=2), quoting Pisier [12, Theorem 5.1] or Paulsen [11, Theorem 8.7] (neither read). The following paragraph bounds the dimension by the total number of rows and columns. The fixed coordinate space of dimension exactly $m+n$ and the empty-index cases are proved here. The inner product is linear in the second entry in Lean.
