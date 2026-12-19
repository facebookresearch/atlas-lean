# Near-optimal exact matrix completion via the golfing scheme

An incoherent $n_1 \times n_2$ matrix of rank $r$ is, with high probability, the unique nuclear-norm minimizer consistent with about $\mu r(n_1 + n_2)\log^2(n_1 + n_2)$ uniformly sampled entries.

Let $M \in \mathbb{R}^{n_1 \times n_2}$ with $n_1 \le n_2$ have rank $r$ and compact singular value decomposition $U\Sigma V^\top$, and incoherence parameters $\mu_0, \mu_1$: $\max_i\|P_Ue_i\|^2 \le \mu_0r/n_1$, $\max_j\|P_Ve_j\|^2 \le \mu_0r/n_2$ and $\max_{a,b}|(UV^\top)_{ab}| \le \mu_1\sqrt{r/(n_1n_2)}$. Observe the entries of $M$ on a multiset $\Omega$ of $m$ index pairs drawn independently and uniformly with replacement from $[n_1] \times [n_2]$.

**Theorem (Recht).** For $\beta > 1$, if

$$
m \ge 32\max\{\mu_0, \mu_1^2\}\,r\,(n_1 + n_2)\,\beta\log^{2}(2n_2),
$$

then $M$ is the unique minimizer of $\|X\|_*$ subject to $X_{ab} = M_{ab}$ for $(a,b) \in \Omega$ with probability at least

$$
1 - 6\log(n_2)(n_1 + n_2)^{2 - 2\beta} - n_2^{2 - 2\sqrt\beta} .
$$

For context, this sharpens the earlier Candes-Recht sample bound; and for the worst case over incoherent rank-$r$ matrices under uniform sampling, Candes and Tao showed that order $\mu_0 n_2 r\log n_2$ observations are necessary for any method, so the bound is optimal up to one logarithmic factor in that worst-case sense.

## Expansion

Uniqueness follows from an approximate dual certificate $Y$ supported on $\Omega$ with $\|P_T(Y) - UV^\top\|_F$ small and $\|P_{T^\perp}(Y)\| < 1/2$, together with injectivity of the sampling operator on the tangent space $T$. The golfing scheme partitions the samples into batches and builds $Y$ iteratively, each batch reducing the tangent-space residual by a constant factor; matrix Bernstein inequalities control each step. A good expansion adds pages for the tangent space of low-rank matrices, the dual certificate lemma and the golfing iteration.

## Depends on

- [Nuclear norm](../../../../../Analysis/approximation-theory/low-rank-matrix-recovery/nuclear-norm.md)

## Proof depends on

- [Duality of the spectral and nuclear norms](../../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/duality-of-the-spectral-and-nuclear-norms/spectral-norm-dual-nuclear-norm.md)
- [Matrix Bernstein inequality, Hermitian case](../../../../../Probability/concentration-inequalities/matrix-concentration-inequalities/matrix-bernstein.md)

## Sources

- Benjamin Recht, *A simpler approach to matrix completion*, Journal of Machine Learning Research 12 (2011), Theorem 2 (journal numbering; threshold and failure probability as displayed). [https://www.jmlr.org/papers/v12/recht11a.html](https://www.jmlr.org/papers/v12/recht11a.html)
