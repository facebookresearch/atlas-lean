# Exact recovery of complete sparse dictionaries by l1 minimization

An invertible $d \times d$ dictionary $D$ is uniquely recoverable with high probability by $\ell_1$ minimization (ER-SpUD) from $N = \Omega(d^2 \log^2 d)$ random $s$-sparse samples whenever sparsity $s = O(\sqrt{d})$.

Let $d \ge 2$, let $D \in \mathbb{R}^{d \times d}$ be an invertible (complete) dictionary, and let $Y = D X \in \mathbb{R}^{d \times N}$ be generated from i.i.d. Bernoulli–Gaussian sparse columns $X_{ij} = B_{ij} G_{ij}$ with $B_{ij} \sim \operatorname{Bernoulli}(\theta)$ and $G_{ij} \sim \mathcal{N}(0, 1)$.

Under the hypotheses of Spielman, Wang, and Wright (2012, Theorem 1), there exist universal constants $c_1, c_2, c_3 > 0$ such that whenever the sparsity rate satisfies $c_1 / d \le \theta \le c_2 / \sqrt{d}$ and the sample count satisfies $N \ge c_3 d^2 \log^2 d$, solving the $\ell_1$ program

$$
\min_{w \in \mathbb{R}^d} \|w^\top Y\|_1 \qquad \text{subject to} \qquad \langle r, w \rangle = 1
$$

as $r$ ranges over sample columns (or pairwise column sums) of $Y$ (the ER-SpUD algorithm) recovers all $d$ rows of $D^{-1}$ up to nonzero scaling and permutation (and hence $D$ up to column scaling and permutation) with probability at least $1 - O(N^{-1})$.

## Expansion

A complete expansion decomposes Spielman–Wang–Wright (2012) into elementary lemmas:

1. **Bernoulli–Gaussian concentration for $\|v^\top X\|_1$.** Prove uniform lower bounds on the empirical $\ell_1$ norm of non-1-sparse combinations $v^\top X$ over the sphere.
2. **Subgradient optimality certificate.** Show that rows of $D^{-1}$ are strict unique minimizers of $\|w^\top Y\|_1$ under a linear constraint $\langle r, w \rangle = 1$ when $r$ is a single-support or pairwise column difference.
3. **Complete basis extraction.** Prove that iterating over $N = \Omega(d^2 \log^2 d)$ constraints recovers all $d$ dictionary atoms with high probability.

## Depends on

- [Identifiability of overcomplete sparse dictionaries up to signed permutation](sparse-dictionary-uniqueness-up-to-signed-permutation.md)
- [Exact sparse feature recovery by l1 minimization under mutual coherence](coherence-exact-l1-sparse-recovery.md)

## Proof depends on

- [Identifiability of overcomplete sparse dictionaries up to signed permutation](sparse-dictionary-uniqueness-up-to-signed-permutation.md)
- [Exact sparse feature recovery by l1 minimization under mutual coherence](coherence-exact-l1-sparse-recovery.md)

## Sources

- D. A. Spielman, H. Wang, and J. Wright, *Exact recovery of sparsely-used dictionaries*, Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), PMLR 23, 37.1–37.18, Theorem 1. <https://proceedings.mlr.press/v23/spielman12.html>
