# El Karoui linearization of inner-product kernel random matrices

In the proportional regime $n \asymp p$, a smooth inner-product kernel matrix $M_{ij} = f(\langle X_i, X_j \rangle / p)$ built from $X_i = \Sigma_p^{1/2} Y_i$ with i.i.d. entries having finite $(4 + \varepsilon)$-th moments concentrates in operator norm around a rank-one plus linear Gram plus scaled identity matrix.

Let $X_1, \dots, X_n \in \mathbb{R}^p$ be i.i.d. random vectors satisfying El Karoui's Theorem 2.1 hypotheses (a)–(f): $n \asymp p$ (both $n/p$ and $p/n$ bounded), $\Sigma_p \succeq 0$ has bounded operator norm $\|\Sigma_p\|_{\mathrm{op}} \le K$ and $\operatorname{Tr}(\Sigma_p) / p \to \tau_0 \in [0, \infty)$, $X_i = \Sigma_p^{1/2} Y_i$ where the coordinates of $Y_i$ are i.i.d. with mean $0$, variance $1$, and finite $(4 + \varepsilon)$-th absolute moment ($\mathbb{E}[|Y_i(k)|^{4 + \varepsilon}] < \infty$ for some $\varepsilon > 0$), and $f : \mathbb{R} \to \mathbb{R}$ is $C^1$ in a neighborhood of $\tau_0$ and $C^3$ in a neighborhood of $0$. Form $M_{ij} = f(\langle X_i, X_j \rangle / p)$.

Then (El Karoui Theorem 2.1) $M$ is asymptotically equivalent in operator norm to

$$
M_{\mathrm{lin}} = \left(f(0) + \frac{f''(0)}{2 p^2} \operatorname{Tr}(\Sigma_p^2)\right) \mathbf{1}_n \mathbf{1}_n^\top + f'(0) \frac{X X^\top}{p} + v_p I_n,
$$

where $v_p = f(\operatorname{Tr}(\Sigma_p)/p) - f(0) - f'(0) \operatorname{Tr}(\Sigma_p)/p$, meaning $\|M - M_{\mathrm{lin}}\|_{\mathrm{op}} \xrightarrow{\mathbb{P}} 0$. In particular, when $M_{\mathrm{lin}}$ has a limiting spectral distribution, the empirical spectral distribution of $M$ converges to that distribution in probability.

## Depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Stieltjes transforms and weak convergence](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)

## Proof depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Stieltjes transforms and weak convergence](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)
- [Taylor's theorem with the Lagrange remainder](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): the third-order term $B$.
- [Bounded linear operator between normed spaces, and its operator norm](../../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the operator norm $\|\cdot\|_2$.
- [Singular values of a linear map](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md): the largest singular value $\sigma_1$ of Lemma A.5.
- [The spectral norm is the largest singular value](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md)
- [Talagrand's concentration inequality around a median](../../../../../Probability/concentration-inequalities/talagrand-s-concentration-inequality/talagrand-concentration-median.md): the concentration of $\|Y_i\|_2$ and of the quadratic forms for entries bounded by $p^{1/2-\delta}$.
- [First Borel–Cantelli lemma](../../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md): the almost-sure bound of Lemma A.3.

## Expansion

- Define, for a real matrix $A$, $\|A\|_2$ as its [operator norm](../../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) for the Euclidean norms and $\sigma_1(A)$ as its largest [singular value](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md), which equals $\|A\|_2$ ([The spectral norm is the largest singular value](../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md)); write $A\circ B$ for the entrywise product; and take the $Y_i$, for every $p$, to be the upper-left $n\times p$ corner of one infinite array of independent entries on a common probability space (El Karoui, 2010, arXiv:1001.0492v1, Section 2.1.3, pp. 8–9).
- Define $\tau_p=\operatorname{trace}(\Sigma_p)/p$, the matrix $W$ with $W_{i,j}=(X_i^\top X_j)^2/p^2$ for $i\ne j$ and $W_{i,i}=0$, the second-order term $A_{i,j}=\frac{f''(0)}2(X_i^\top X_j/p)^2\mathbb 1_{i\ne j}$ and the third-order term $B_{i,j}=\frac{f^{(3)}(\xi_{i,j})}6(X_i^\top X_j/p)^3\mathbb 1_{i\ne j}$, with $\xi_{i,j}$ between $0$ and $X_i^\top X_j/p$, where $f(X_i^\top X_j/p)=f(0)+f'(0)X_i^\top X_j/p+A_{i,j}+B_{i,j}$ for every $i\ne j$ such that $f$ is $C^3$ on an open interval containing $0$ and $X_i^\top X_j/p$, by [Taylor's theorem with the Lagrange remainder](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md) (El Karoui, 2010, arXiv:1001.0492v1, Section 2.2, proof of Theorem 2.1, pp. 11–13).
- Prove that if the entries of the $Y_i$ have $4+\varepsilon$ absolute moments and $n\asymp p$, then almost surely the array $(Y_{i,j})$ equals the truncated array $(Y_{i,j}\mathbb 1_{|Y_{i,j}|\le p^{1/2-\delta}})$ for all large $p$, for some $\delta>0$ (stated without proof in El Karoui, 2010, arXiv:1001.0492v1, Section 2.2, proof of Theorem 2.1, p. 12).
- Prove that if $\{Y_i\}$ are i.i.d. with i.i.d. entries of mean $0$, variance $1$ and $m\ge4$ absolute moments bounded in $p$, the $\Sigma_p$ are positive semidefinite with uniformly bounded operator norms and $n/p$ is bounded, then for every $\varepsilon>0$, almost surely, $\max_{i,j}|Y_i^\top\Sigma_pY_j/p-\delta_{i,j}\operatorname{trace}(\Sigma_p)/p|\le p^{-1/2+2/m}(\log p)^{(1+\varepsilon)/2}$ for all large $p$ (El Karoui, 2010, arXiv:1001.0492v1, Lemma A.3, p. 45).
- Prove that, with $S$ the matrix $XX^\top/p$ with its diagonal set to $0$ and $S_U$ the same matrix built from the centred truncated vectors, $\|S-S_U\|_2\to0$ almost surely (El Karoui, 2010, arXiv:1001.0492v1, Section 2.2, proof of Theorem 2.1, p. 12).
- Prove that $\|S\circ S-S_U\circ S_U\|_2\to0$ almost surely (El Karoui, 2010, arXiv:1001.0492v1, Section 2.2, proof of Theorem 2.1, p. 13).
- Prove that, for the truncated vectors, centred and rescaled to unit variance, $\mathbb E\operatorname{trace}(\widetilde W^4)\to0$, where $\widetilde W=W-\frac{\operatorname{trace}(\Sigma_p^2)}{p^2}(\mathbf 1\mathbf 1^\top-I_n)$ (El Karoui, 2010, arXiv:1001.0492v1, Section 2.2, proof of Theorem 2.1, pp. 14–20).
- Prove that $\bigl\|W-\frac{\operatorname{trace}(\Sigma_p^2)}{p^2}(\mathbf 1\mathbf 1^\top-I_n)\bigr\|_2\to0$ in probability (El Karoui, 2010, arXiv:1001.0492v1, Section 2.2, proof of Theorem 2.1, p. 21).
- Prove that $\|W\|_2$ is bounded in probability (El Karoui, 2010, arXiv:1001.0492v1, Section 2.2, proof of Theorem 2.1, p. 21).
- Prove that if $M$ is a real symmetric matrix with nonnegative entries and $E$ is a real symmetric matrix with $\max_{i,j}|E_{i,j}|\le\zeta$, then $\sigma_1(E\circ M)\le\zeta\sigma_1(M)$ (El Karoui, 2010, arXiv:1001.0492v1, Lemma A.5, pp. 49–50).
- Prove that the third-order term $B$ satisfies $\|B\|_2\to0$ in probability (El Karoui, 2010, arXiv:1001.0492v1, Section 2.2, proof of Theorem 2.1, p. 21).
- Prove that the diagonal matrix with entries $f(\|X_i\|_2^2/p)$ satisfies $\|\operatorname{diag}(f(\|X_i\|_2^2/p))-f(\tau_p)I_n\|_2\to0$ almost surely (El Karoui, 2010, arXiv:1001.0492v1, Section 2.2, proof of Theorem 2.1, p. 22).
- Prove that the diagonal matrix with entries $f(0)+f'(0)\|X_i\|_2^2/p+f''(0)\operatorname{trace}(\Sigma_p^2)/(2p^2)$ is approximated in operator norm by $(f(0)+f'(0)\tau_p)I_n$ almost surely (El Karoui, 2010, arXiv:1001.0492v1, Section 2.2, proof of Theorem 2.1, p. 22).
- Prove that if $K_n$ and $M_n$ are real symmetric $n\times n$ matrices, the spectral distributions of $K_n$ converge weakly to a probability distribution and $\|M_n-K_n\|_2\to0$, then the spectral distributions of $M_n$ converge weakly to the same distribution (El Karoui, 2010, arXiv:1001.0492v1, Lemma 2.1(2), pp. 31–32).

## Sources

- N. El Karoui, *The spectrum of kernel random matrices*, The Annals of Statistics 38(1) (2010), 1–50, Theorem 2.1. <https://doi.org/10.1214/08-AOS648>
- arXiv:1001.0492v1 (2010), the Institute of Mathematical Statistics' electronic reprint of the published article (its pagination differs), read; published as N. El Karoui, *The Annals of Statistics* 38(1) (2010), 1–50.
