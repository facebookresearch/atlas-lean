# Folded-spectrum identifiability for piecewise families with growing pieces

When the ancestral state of each site is unknown, only the folded spectrum is observed: for a sample of size $n$, $\chi_{n,i} = (\xi_{n,i} + \xi_{n,n-i})/(1 + \delta_{i,n-i})$ for $1 \le i \le \lfloor n/2 \rfloor$. Let $F$ be a family of positive continuous population size functions on $\mathbb R_{\ge 0}$, and let $M_K(F)$ be the piecewise models over $F$ with at most $K$ pieces: population size functions $\eta$ with change points $0 = t_0 < t_1 < \cdots < t_p < t_{p+1} = \infty$, $p \le K - 1$, and $\eta(t) = f_i(t - t_{i-1})$ on $[t_{i-1}, t_i)$ with $f_i \in F$ (Bhaskar and Song 2014, Definitions 1 and 2). For families in which every member $f$ has $R_f(\infty) = \infty$ and a time-rescaled version of exponential order less than $1$, Bhaskar and Song's folded-spectrum theorem is stated in [identifiability of piecewise-exponential demographies from the frequency spectrum](identifiability-of-piecewise-exponential-demographies-from-the-sfs.md) (Theorem 12 there) and is not restated here. This page concerns families that contain members outside that class, such as growing exponential pieces, for which $R_f(\infty) < \infty$ and the time-rescaled version $\tilde f$ is defined only on $R_f(\mathbb R_{\ge 0})$ (their Definition 4). The sign change complexity $S(F)$ is the supremum, over $f_1, f_2 \in F$ and $a \ge 0$, of the number of sign changes of $\tau \mapsto \tilde f_1(\tau) - \tilde f_2(\tau - a)$ on its domain (their (2), Definitions 3 and 4, (5)). Two models are equivalent if they are related by the rescaling $\zeta(t) = \kappa\eta(t/\kappa)$, $\kappa > 0$, of Lemma 10. Bhaskar and Song (2014, Theorem 12) prove that if $S(F) < \infty$ and $n \ge 2(2K - 1)(1 + S(F))$, then each expected folded spectrum is consistent with a unique equivalence class of models in $M_K(F)$; the proof rests on a symmetry of the matrix relating branch lengths to first-coalescence means (their Lemma 13). The target is this statement for such families, among the models of $M_K(F)$ whose expected spectrum is finite (first-coalescence means $c_2, \dots, c_n$ finite), with the folded bound kept separate from the unfolded one.

## Depends on

- [Folded site frequency spectrum](../../expected-site-frequency-spectrum/folded-count.md)

## Proof depends on

- [Expected epoch lengths and first-coalescence means](epoch-lengths-first-coalescence-means.md)
- [Sign-variation bound for Laplace transforms](../../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/sign-variation-bound-for-laplace-transforms.md)
- [Truncated site frequency spectrum and its Polanski–Kimmel representation](../../expected-site-frequency-spectrum/truncated-site-frequency-spectrum/truncated-sfs-and-its-polanski-kimmel-representation.md)

## Expansion

- The [folded spectrum](../../expected-site-frequency-spectrum/folded-count.md) and its expectation.
- Prove that the constants $W_{b,m}$ of the [Polanski–Kimmel representation](../../expected-site-frequency-spectrum/truncated-site-frequency-spectrum/truncated-sfs-and-its-polanski-kimmel-representation.md) $\gamma_{n,b}=\sum_{m=2}^nW_{b,m}c_m$, where $\gamma_{n,b}$ is the expected total length of branches subtending $b$ leaves and $c_m=E[T_{m,m}]$, satisfy $W_{n-b,m}=(-1)^mW_{b,m}$ for $1\le b\le n-1$ and $2\le m\le n$ (Bhaskar and Song, 2014, arXiv:1309.5056v3, Lemma 13, pp. 2486–2487).
- Prove that the kernel of the $\lfloor n/2\rfloor\times(n-1)$ matrix $Y=ZW$, where $Z_{d,j}=1$ if $j\in\{d,n-d\}$ and $Z_{d,j}=0$ otherwise, is spanned by the unit vectors $e_m$ with $m$ odd and $3\le m\le n$ (Bhaskar and Song, 2014, arXiv:1309.5056v3, proof of Theorem 12, p. 2488).
- Prove that two models in $M_K(F)$ with the same vector $Z\gamma$, where $\gamma=(\gamma_{n,1},\ldots,\gamma_{n,n-1})$, have the same first-coalescence mean $c_m$ for every even $m$ with $2\le m\le n$ (Bhaskar and Song, 2014, arXiv:1309.5056v3, proof of Theorem 12, p. 2488).
- Prove that if $\lceil(n-1)/2\rceil>(2K-2)+(2K-1)S(F)$, then two distinct models in $M_K(F)$ do not have the same first-coalescence means $c_m$ for all even $m$ (stated without proof in Bhaskar and Song, 2014, arXiv:1309.5056v3, proof of Theorem 12, p. 2489).
- Whether the folded bound is tight, as a separate question.

## Sources

- A. Bhaskar and Y. S. Song, Descartes' rule of signs and the identifiability of population demographic models from genomic variation data, Ann. Statist. 42 (2014), 2469–2493, Definitions 1–4, equation (5), Lemma 10, Theorem 12 and Lemma 13. <https://arxiv.org/abs/1309.5056>
- arXiv:1309.5056v3 (2014), read; published as A. Bhaskar and Y. S. Song, Ann. Statist. 42 (2014), 2469–2493.
