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

A complete expansion isolates the two ingredients of Lemma 39 in Brukhim, Carmon, Dinur, Moran, and Yehudayoff (2022):

1. **Weak list-covering step from Proposition 32.** Apply the finite-DS list learner on $d_{\mathrm{DS}} + t$ examples (which covers at least a $(t + 1) / (d_{\mathrm{DS}} + t + 1)$ fraction of any empirical distribution on $S$ using menus of size $\binom{d_{\mathrm{DS}} + t}{t}$) to find one subsample of size $d_{\mathrm{DS}} + t$ covering that fraction of the currently uncovered examples.
2. **Greedy set-cover iteration.** Repeat for $\ell = \lfloor \frac{d_{\mathrm{DS}} + t + 1}{t + 1} \log(2 n) \rfloor$ rounds, concatenating the $\ell$ subsamples into $S'$ of size $r_1 = \ell (d_{\mathrm{DS}} + t)$ and outputting the union of the $\ell$ menus (of cardinality at most $\ell \binom{d_{\mathrm{DS}} + t}{t} \le \binom{d_{\mathrm{DS}} + t + 1}{t + 1} \log(2n)$).

## Sources

- N. Brukhim, D. Carmon, I. Dinur, S. Moran, and A. Yehudayoff, *A characterization of multiclass learnability*, Proceedings of the 63rd IEEE Annual Symposium on Foundations of Computer Science (FOCS 2022), 943–955, Proposition 32 and Lemma 39. <https://doi.org/10.1109/FOCS54457.2022.00093>
