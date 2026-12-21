# Exact recovery of complete sparse dictionaries by l1 minimization

An invertible $d \times d$ dictionary $D$ is uniquely recoverable with high probability by $\ell_1$ minimization (ER-SpUD) from $N = \Omega(d^2 \log^2 d)$ random $s$-sparse samples whenever sparsity $s = O(\sqrt{d})$.

Let $d \ge 2$, let $D \in \mathbb{R}^{d \times d}$ be an invertible (complete) dictionary, and let $Y = D X \in \mathbb{R}^{d \times N}$ be generated from i.i.d. Bernoulli–Gaussian sparse columns $X_{ij} = B_{ij} G_{ij}$ with $B_{ij} \sim \operatorname{Bernoulli}(\theta)$ and $G_{ij} \sim \mathcal{N}(0, 1)$.

Under the hypotheses of Spielman, Wang, and Wright (2012, Theorem 8), there exist constants $\alpha, c_1 > 0$ and $d_0$ such that for every $d > d_0$, whenever the sparsity rate satisfies $2 / d \le \theta \le \alpha / \sqrt{d}$ and the sample count satisfies $N > c_1 d^2 \log^2 d$, solving the $\ell_1$ program

$$
\min_{w \in \mathbb{R}^d} \|w^\top Y\|_1 \qquad \text{subject to} \qquad \langle r, w \rangle = 1
$$

as $r$ ranges over sums of two columns of $Y$ (the ER-SpUD(DC) algorithm) recovers, with overwhelming probability, all $d$ rows of $X$ among the vectors $w^\top Y$ (and hence $D$ up to column scaling and permutation).

## Expansion

1. **Uniform Bernoulli–Gaussian concentration.** Prove lower bounds on the empirical norm $\|v^\top X\|_1$ that hold simultaneously for Euclidean unit vectors $v\in\mathbb R^d$ with at least two nonzero coordinates. The deterministic projection inequality does not give these probability bounds.
2. **Strict optimality for two-column constraints.** In coefficient coordinates, identify favorable sums of two distinct sample columns and prove that each such constraint has the appropriate normalized coordinate vector as its unique minimizer, by a subgradient certificate or an equivalent strict objective comparison. This requires both ruling out coordinates outside the support of the constraint and proving strict optimality within that support. Transforming back gives the corresponding scaled row of $D^{-1}$.
3. **Complete basis extraction.** At the stated sample size, prove that the sums from disjoint sample pairs yield, with high probability, a candidate proportional to each of the $d$ true coefficient rows. Then justify that the greedy rule selects a full-rank set of those rows, rather than other candidates, so the dictionary can be recovered up to scaling and permutation.

## Depends on

- [Identifiability of overcomplete sparse dictionaries up to signed permutation](sparse-dictionary-uniqueness-up-to-signed-permutation.md)
- [Exact sparse feature recovery by l1 minimization under mutual coherence](coherence-exact-l1-sparse-recovery.md)

## Proof depends on


- [Identifiability of overcomplete sparse dictionaries up to signed permutation](sparse-dictionary-uniqueness-up-to-signed-permutation.md)
- [Exact sparse feature recovery by l1 minimization under mutual coherence](coherence-exact-l1-sparse-recovery.md)
- [Change of variables to coefficient coordinates in ER-SpUD](er-spud-coefficient-change-of-variables.md)
- [Deterministic support-projection bound for the ER-SpUD objective](er-spud-support-projection-bound.md)
- [Greedy selection of independent ER-SpUD candidates](er-spud-greedy-row-selection.md)

## Sources

- D. A. Spielman, H. Wang, and J. Wright, *Exact recovery of sparsely-used dictionaries*, Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), PMLR 23, 37.1–37.18, Theorems 1 and 8. <https://proceedings.mlr.press/v23/spielman12.html>
