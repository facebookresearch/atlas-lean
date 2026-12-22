# List sample compression with bounded menus from a finite-DS list learner

Iteratively boosting the finite-DS one-inclusion list learner converts every $\mathcal{H}$-realizable sample of size $n$ into an $n \to r_1$ list sample compression scheme with $r_1 \le \frac{d_{\mathrm{DS}} + t + 1}{t + 1}(d_{\mathrm{DS}} + t)\log(2n)$ and menu size $p \le \binom{d_{\mathrm{DS}} + t + 1}{t + 1}\log(2n)$, independent of $|\mathcal{Y}|$.

Let $\mathcal{H} \subseteq \mathcal{Y}^{\mathcal{X}}$ be a multiclass hypothesis class with finite DS dimension $d_{\mathrm{DS}} = \mathrm{DSdim}(\mathcal{H}) < \infty$ and arbitrary (possibly infinite) label set $\mathcal{Y}$. For every pair of positive integers $n, t \ge 1$, there exists a deterministic **$n \to r_1$ list sample compression scheme** $(\kappa_1, \rho_1)$ with compression size $r_1$ and menu size $p$ satisfying (Brukhim–Carmon–Dinur–Moran–Yehudayoff Lemma 39)

$$
r_1 \le \frac{d_{\mathrm{DS}} + t + 1}{t + 1} (d_{\mathrm{DS}} + t) \log(2 n), \qquad p \le \binom{d_{\mathrm{DS}} + t + 1}{t + 1} \log(2 n),
$$

such that for every $\mathcal{H}$-realizable sample $S = ((x_1, y_1), \dots, (x_n, y_n))$, $\kappa_1(S)$ selects a subsequence $S'$ of at most $r_1$ examples from $S$, and the reconstructed menu $\mu = \rho_1(S') : \mathcal{X} \to \{A \subseteq \mathcal{Y} : |A| \le p\}$ satisfies $y_i \in \mu(x_i)$ for all $1 \le i \le n$.

## Depends on

- [Finite DS dimension gives a list PAC learner from one-inclusion orientations](../list-learning-and-multiclass-pseudo-cubes/finite-ds-dimension-list-learner.md)
- [k-pseudo-cubes and the k-DS dimension](../list-learning-and-multiclass-pseudo-cubes/k-pseudo-cube.md)

## Proof depends on

- [Finite DS dimension gives a list PAC learner from one-inclusion orientations](../list-learning-and-multiclass-pseudo-cubes/finite-ds-dimension-list-learner.md)

## Expansion

- Define, with $\log$ to base $2$, $\ell=\lfloor\frac{d_{\mathrm{DS}}+t+1}{t+1}\log(2n)\rfloor$, $\alpha=\frac{t+1}{d_{\mathrm{DS}}+t+1}$, and the reconstruction $\rho_1$ that splits a sample $S'$ of size $r_1=(d_{\mathrm{DS}}+t)\ell$ into $\ell$ contiguous blocks $S_1',\dots,S_\ell'$ of size $d_{\mathrm{DS}}+t$ and outputs the menu $\mu(x)=\bigcup_{j=1}^\ell\mu_j(x)$, where $\mu_j=L_{\mathcal H,t}(S_j')$ is the $\binom{d_{\mathrm{DS}}+t}{t}$-menu of the finite-DS list learner on $S_j'$ (Brukhim et al., 2022, arXiv:2203.01550v1, Section 4.4, proof of Lemma 39).
- Prove that the menu $\mu$ has list size at most $\binom{d_{\mathrm{DS}}+t+1}{t+1}\log(2n)$ (stated without proof in Brukhim et al., 2022, arXiv:2203.01550v1, Section 4.4, proof of Lemma 39).
- Prove that for a sample $S'_1$ of $d_{\mathrm{DS}}+t$ independent draws from the uniform distribution on the $n$ examples of an $\mathcal H$-realizable $S$, the expected number of examples $(x_i,y_i)$ of $S$ with $y_i\in\mu_1(x_i)$, where $\mu_1=L_{\mathcal H,t}(S'_1)$, is at least $\alpha n$ (Brukhim et al., 2022, arXiv:2203.01550v1, Section 4.4, proof of Lemma 39).
- Prove that some subsample $S'_1$ of $d_{\mathrm{DS}}+t$ examples of $S$ has $y_i\in\mu_1(x_i)$ for at least $\alpha n$ examples $(x_i,y_i)$ of $S$ (Brukhim et al., 2022, arXiv:2203.01550v1, Section 4.4, proof of Lemma 39).
- Prove that for every nonempty set $R$ of examples of $S$ some subsample $S'_j$ of $d_{\mathrm{DS}}+t$ examples of $R$ has $\mu_j=L_{\mathcal H,t}(S'_j)$ with $y_i\in\mu_j(x_i)$ for at least $\alpha|R|$ examples of $R$ (Brukhim et al., 2022, arXiv:2203.01550v1, Section 4.4, proof of Lemma 39).
- Prove that $(1-\alpha)^\ell n<1$ (stated without proof in Brukhim et al., 2022, arXiv:2203.01550v1, Section 4.4, proof of Lemma 39).

## Sources

- N. Brukhim, D. Carmon, I. Dinur, S. Moran, and A. Yehudayoff, *A characterization of multiclass learnability*, Proceedings of the 63rd IEEE Annual Symposium on Foundations of Computer Science (FOCS 2022), 943–955, Proposition 32 and Lemma 39. <https://doi.org/10.1109/FOCS54457.2022.00093>
- arXiv:2203.01550v1 (2022), read; published as N. Brukhim, D. Carmon, I. Dinur, S. Moran and A. Yehudayoff, *Proceedings of the 63rd IEEE Annual Symposium on Foundations of Computer Science* (FOCS 2022), 943–955.
