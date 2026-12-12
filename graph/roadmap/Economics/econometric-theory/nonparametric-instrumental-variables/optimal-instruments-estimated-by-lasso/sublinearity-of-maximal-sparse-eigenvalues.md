# Sublinearity of maximal sparse eigenvalues

For a symmetric positive semidefinite $p \times p$ matrix $M$ and an integer $m \ge 1$, let

$$
\phi_{\max}(m)(M) = \max\{\delta'M\delta : \|\delta\|_0 \le m,\ \|\delta\|_2 = 1\}
$$

be the maximal $m$-sparse eigenvalue of [the sparse eigenvalues](sparse-optimal-instruments-and-lasso.md).

**Theorem.** For every integer $k \ge 1$ and real $\ell \ge 1$,

$$
\phi_{\max}(\lceil \ell k\rceil)(M) \le \lceil \ell\rceil\, \phi_{\max}(k)(M).
$$

**Proof.** Write $\phi(m) = \phi_{\max}(m)(M)$. The maximum exists: the feasible set is a finite union of unit spheres of coordinate subspaces, which is compact, and $\delta \mapsto \delta'M\delta$ is continuous.

*Splitting.* Put $L = \lceil\ell\rceil$ and let $\bar\alpha$ attain $\phi(\lceil\ell k\rceil)$. Its support has at most $\lceil\ell k\rceil \le Lk$ elements, since $Lk$ is an integer at least $\ell k$. Partition the support into $L$ disjoint sets of at most $k$ elements each, and let $\alpha_1, \dots, \alpha_L$ be the restrictions of $\bar\alpha$ to these sets. Then $\bar\alpha = \sum_i \alpha_i$, $\|\alpha_i\|_0 \le k$ and $\sum_i \|\alpha_i\|_2^2 = \|\bar\alpha\|_2^2 = 1$.

*Bounding.* Since $M$ is positive semidefinite, $(\alpha_i - \alpha_j)'M(\alpha_i - \alpha_j) \ge 0$, so $2\alpha_i'M\alpha_j \le \alpha_i'M\alpha_i + \alpha_j'M\alpha_j$. Hence

$$
\phi(\lceil\ell k\rceil) = \sum_{i,j}\alpha_i'M\alpha_j \le \sum_{i,j}\tfrac12(\alpha_i'M\alpha_i + \alpha_j'M\alpha_j) = L\sum_i \alpha_i'M\alpha_i.
$$

For $\alpha_i \ne 0$, $\alpha_i/\|\alpha_i\|_2$ is feasible for $\phi(k)$, so $\alpha_i'M\alpha_i \le \|\alpha_i\|_2^2\,\phi(k)$; this also holds for $\alpha_i = 0$. Summing gives

$$
\phi(\lceil\ell k\rceil) \le L\,\phi(k)\sum_i\|\alpha_i\|_2^2 = L\,\phi(k).
$$

The source proves this as its Lemma 9 with the same splitting; this page restricts to $k \ge 1$, for which the maximum is over a nonempty set.

## Depends on

- [Sparse models for optimal instruments and Lasso estimation](sparse-optimal-instruments-and-lasso.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof is written out on the page.

## Sources

- A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, "Sparse models and methods for optimal instruments with an application to eminent domain", *Econometrica* 80(6):2369–2429, 2012, <https://doi.org/10.3982/ECTA9626>: Appendix, Lemma 9 and its proof.
