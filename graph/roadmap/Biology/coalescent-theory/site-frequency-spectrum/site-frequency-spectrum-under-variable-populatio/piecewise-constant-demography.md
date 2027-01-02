# Lineage counts and epoch lengths for piecewise-constant histories

For a piecewise-constant history with sizes $\nu_j$ on $[s_j, s_{j+1})$, the integrated intensity $\Lambda$ is piecewise linear with slope $1/\nu_j$ on piece $j$, and by the time-change representation $P(A^v_n(t) = k) = g_{nk}(\Lambda(t))$ of Tavaré (2004, Section 2.4), with $g_{nk}$ Tavaré's formula for the constant-size lineage count. On piece $j$, $\Lambda(t) = \Lambda(s_j) + (t - s_j)/\nu_j$, so the law of the number of lineages at the end of a piece is the constant-size transition semigroup $e^{(s_{j+1} - s_j)Q/\nu_j}$, with $Q$ the generator of Kingman's block-counting process, applied to its law at the start, and the laws at the change points compose by these matrix exponentials. Integrating over pieces gives the expected time with $k$ lineages,

$$E[T^v_k] = \sum_{j=0}^{K-1} \nu_j \int_{\Lambda(s_j)}^{\Lambda(s_{j+1})} g_{nk}(u)\, du,$$

with $\Lambda(s_K) = \infty$, a finite sum of exponentials in the $\Lambda(s_j)$ since each $g_{nk}$ is a linear combination of $e^{-\binom m2 u}$. Identifiability of such piecewise histories from the expected spectrum (Bhaskar and Song 2014) is stated in [identifiability of piecewise-exponential demographies from the frequency spectrum](sign-change-complexity-and-demographic-identifiability/identifiability-of-piecewise-exponential-demographies-from-the-sfs.md) and is not restated here.

## Depends on

- [Clock and epoch lengths of the variable-size coalescent](deterministic-coalescent-time-change.md)
- [Piecewise-constant population-size history](piecewise-history.md)
- [Closed form of the first-coalescence times](choose-two-mul-first-coal-mean.md)
- [Tavaré's formula for the number of ancestral lineages](../../ancestral-lineage-counting-and-tavar-s-formula/tavare-prob.md)
- [Generator of Kingman's block-counting process](../../ancestral-lineage-counting-and-tavar-s-formula/block-counting-generator.md)

## Proof depends on

- [Tail sums of epoch means in terms of first-coalescence means](sign-change-complexity-and-demographic-identifiability/tail-sums-first-coalescence-relation.md)
- [Expected epoch lengths and first-coalescence means](sign-change-complexity-and-demographic-identifiability/epoch-lengths-first-coalescence-means.md)

## Expansion

1. The piecewise-linear clock and its values at the change points.
2. The law of the lineage count at each change point as a product of matrix exponentials of the block-counting generator.
3. The occupation-time formula for $E[T^v_k]$ as a finite sum over pieces, and its closed form from Tavaré's formula.
4. The resulting exact expected spectrum for a piecewise-constant history.

The [triangular first-coalescence formula](sign-change-complexity-and-demographic-identifiability/tail-sums-first-coalescence-relation.md) gives an alternative way to compute cumulative mean occupation times, and the triangular system is [invertible](sign-change-complexity-and-demographic-identifiability/epoch-lengths-first-coalescence-means.md). Assume $K\ge1$, $n\ge2$ and $2\le k\le n$. The last piece of the history is constant with finite size, so the first-coalescence times are integrable, as that formula requires. For this route, evaluate the closed-form first-coalescence means, then take differences of consecutive cumulative times to obtain the individual mean epoch lengths. The direct derivation still needs to specify the clock at the change points, compose the lineage-count transition laws, integrate Tavaré's formula over each piece, and substitute the resulting epoch lengths into the expected-spectrum formula.

## Sources

- S. Tavaré, Ancestral inference in population genetics, in *Lectures on Probability Theory and Statistics*, Lecture Notes in Math. 1837, Springer, 2004, 1–188, Sections 2.3 and 2.4.
- A. Bhaskar and Y. S. Song, Descartes' rule of signs and the identifiability of population demographic models from genomic variation data, Ann. Statist. 42 (2014), 2469–2493, Introduction, Lemmas 1 and 10, Corollaries 7–9 and Theorem 11. <https://arxiv.org/abs/1309.5056>
