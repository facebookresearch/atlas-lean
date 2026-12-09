# Dictionary spark, sparse-representation uniqueness, and coherence lower bound

Every $s$-sparse linear representation $x = Dz$ is unique whenever $2s < \operatorname{spark}(D)$, and for a unit-column dictionary with positive mutual coherence $\mu(D) > 0$, Gershgorin's bound yields $\operatorname{spark}(D) \ge 1 + 1/\mu(D)$.

Let $d \ge 1$ and $m \ge 2$, and let $D \in \mathbb{R}^{d \times m}$ have no zero columns. The **spark** of $D$, denoted $\operatorname{spark}(D) \in \{2, \dots, m\} \cup \{+\infty\}$, is the smallest number of linearly dependent columns of $D$ (with $\operatorname{spark}(D) = +\infty$ when $D$ has full column rank).

1. **Uniqueness of sparse codes (Donoho–Elad).** For an integer $s \ge 1$, every $s$-sparse vector $z \in \mathbb{R}^m$ ($\|z\|_0 \le s$) is the unique $s$-sparse solution of $D\tilde{z} = Dz$ if and only if $2s < \operatorname{spark}(D)$.
2. **Coherence lower bound on spark.** If $D$ has unit-norm columns and $\mu(D) > 0$, then

$$
\operatorname{spark}(D) \ge 1 + \frac{1}{\mu(D)}.
$$

(If $\mu(D) = 0$, the columns are orthonormal and $\operatorname{spark}(D) = +\infty$.) Consequently, whenever $2s < 1 + 1/\mu(D)$, every $s$-sparse superposition $x = Dz$ has a unique $s$-sparse feature decomposition.

**Proof outline.** For (1), $D z = D z'$ with $\|z\|_0, \|z'\|_0 \le s$ and $z \ne z'$ gives a nonzero kernel vector $h = z - z'$ with $1 \le \|h\|_0 \le 2s$, which exists iff $\operatorname{spark}(D) \le 2s$. For (2), if $k = \operatorname{spark}(D) \le m$, there is a $k$-column submatrix $D_S$ with a nontrivial kernel vector $v$; the Gram matrix $G_S = D_S^\top D_S$ has $0$ as an eigenvalue, diagonal entries $1$, and off-diagonal row sums bounded by $(k - 1)\mu(D)$, so $1 \le (k - 1)\mu(D)$.

## Depends on

- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)

## Proof depends on

- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)
- [Spectral radius under a row-sum bound](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/row-sum-bounds-on-eigenvalues/spectral-radius-le-one-of-row-sum-le-one.md)

## Sources

- D. L. Donoho and M. Elad, *Optimally sparse representation in general (nonorthogonal) dictionaries via $\ell^1$ minimization*, Proceedings of the National Academy of Sciences 100(5) (2003), 2197–2202, Definition 1, Theorem 3, Corollary 1, and Theorems 4–5. <https://doi.org/10.1073/pnas.0437847100>
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser, 2013, Section 2.2 (spark) and Section 5.1 (coherence lower bound on spark). <https://doi.org/10.1007/978-0-8176-4948-7>
