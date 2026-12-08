# Dirichlet convolution law of realization numbers

This page asks how the tree realization number of a barcode is distributed when the permutation type of the barcode is drawn uniformly at random from all permutations of a fixed size.

**Setting.** A *merge tree* is a rooted tree with a height function. The height function is a function $h$ on its vertices that does not decrease from a child to its parent and takes the value $\infty$ at the root, so the sublevel-set components of the tree merge as the height increases. Its 0-dimensional persistence barcode records, by the elder rule, a bar $[b, d)$ for each branch, born at a leaf height $b$ and dying at the height $d$ where it merges into an older branch, plus one infinite bar $[b_0, \infty)$. A *strict* barcode $B = \{[b_0, \infty)\} \cup \{[b_i, d_i)\}_{i=1}^n$ has distinct endpoints, ordered by $b_0 < b_1 < \dots < b_n$. The *tree realization number* $R(B)$ is the number of isomorphism classes of merge trees (isomorphisms preserving heights) whose barcode is $B$.

Write $S_n$ for the symmetric group of all permutations of $\{1, \dots, n\}$. The *permutation type* $\sigma(B) \in S_n$ of $B$ maps birth order to death order. In other words, $\sigma(B)(i) = k$ when $d_i$ is the $k$-th smallest of the deaths $d_1, \dots, d_n$. The *left inversion vector* of $\sigma \in S_n$ is $l_i(\sigma) = \#\{j \le i : \sigma(j) \ge \sigma(i)\}$, $i = 1, \dots, n$. For $\sigma \in S_n$, write $R(\sigma) = \prod_{i=1}^n l_i(\sigma)$. This is the tree realization number $R(B)$ of every strict barcode $B$ of permutation type $\sigma$. For each $k \ge 1$, $\pi_k$ is the law of $R(\sigma)$ when $\sigma$ is uniform on $S_k$. For each $k \ge 1$, $U_k$ is the uniform distribution on $\{1, \dots, k\}$, which gives probability $1/k$ to each of $1, \dots, k$. In particular, $U_1$ gives probability $1$ to the value $1$. Sums over $ab = c$ run over pairs of positive integers $a, b$ with product $c$.

**Theorem.** If $\sigma$ is uniform on $S_n$, the law $\pi_n$ of $R(\sigma)$ satisfies $\pi_1 = U_1$ and $\pi_k = U_k * \pi_{k-1}$, where $U_k$ is uniform on $\{1, \dots, k\}$ and $*$ is Dirichlet convolution, $\pi_k(c) = \sum_{ab = c} U_k(a)\,\pi_{k-1}(b)$; that is, $R(\sigma)$ is distributed as a product of independent uniform variables on $\{1\}, \{1,2\}, \dots, \{1, \dots, n\}$.

## Expansion

Uniform random permutations have independent left inversion entries with $l_i$ uniform on $\{1, \dots, i\}$, giving the Dirichlet-convolution law.

## Sources

- Justin Curry, Jordan DeSha, Adélie Garin, Kathryn Hess, Lida Kanari and Brendan Mallery, "From trees to barcodes and back again II: Combinatorial and probabilistic aspects of a topological inverse problem", Computational Geometry 116 (2024), 102031, <https://doi.org/10.1016/j.comgeo.2023.102031>; numbering as in arXiv:2107.11212v2: Theorem 4.1.
