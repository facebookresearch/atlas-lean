# Vu-Lei minimax sparse principal subspace estimation

For row-sparse principal subspaces, Vu and Lei prove a minimax lower bound and a matching high-probability upper bound for an $\ell_q$-constrained estimator, of order $R_q[\sigma^2(d+\log p)/n]^{1-q/2}$ in the sparse high-dimensional regime.

**Theorem (Vu–Lei).** Let $X_i=\mu+\Sigma^{1/2}Z_i$, $i\le n$, with $Z_i$ i.i.d., $\mathbb EZ_i=0$, $\operatorname{Var}Z_i=I_p$ and $\|Z_i\|_{\psi_2}\le L$ for a constant $L\ge\sqrt{8/3}$; let $\Sigma$ have eigenvalues $\lambda_1\ge\cdots\ge\lambda_p$ with $\lambda_d>\lambda_{d+1}$, $S$ the span of the top $d$ eigenvectors and $\sigma_d^2=\lambda_1\lambda_{d+1}/(\lambda_d-\lambda_{d+1})^2$. For $0\le q\le1$ and $V$ an orthonormal basis of $S$, the row-sparse class $\mathcal P_q(\sigma^2,R_q)$ requires $\sigma_d^2\le\sigma^2$ and $\sum_{j=1}^p\|v_{j*}\|_2^q\le R_q$ (row count $\le R_0$ if $q=0$), with $d\le R_q\le d^{q/2}p^{1-q/2}$. Loss: $\|\sin\Theta(\hat S,S)\|_F^2=\frac12\|\Pi_{\hat S}-\Pi_S\|_F^2$.

Here $\|Z\|_{\psi_2}$ is the supremum over unit vectors $b$ of $\inf\{C>0:\mathbb E\exp(\langle Z,b\rangle^2/C^2)\le2\}$. A standard Gaussian vector has $\|Z\|_{\psi_2}=\sqrt{8/3}$, so the class contains the Gaussian models that the lower bound uses. The source takes $L=1$, but then the class is empty: by Jensen's inequality, unit variance forces $\|Z\|_{\psi_2}\ge1/\sqrt{\ln2}>1$. The constants $c$, $c_1$ and $c_3$ below may depend on $L$.

1. (lower bound; Theorems 3.1–3.2) Assume Condition 1: $(R_q-d)\big[\frac{\sigma^2}{n}\big(d+\log\frac{(p-d)^{1-q/2}}{R_q-d}\big)\big]^{1-q/2}\le M$ for a constant $M$; Condition 2: $4\le p-d$ and $2d\le R_q-d\le(p-d)^{1-q/2}$; and, for $q>0$, Condition 3: $T^a\le\gamma^{q/2}$ for a constant $a<1$, where $T=(R_q-d)/(p-d)^{1-q/2}$ and $\gamma=(p-d)\sigma^2/n$. Then

$$
\inf_{\hat S}\sup_{\mathcal P_q(\sigma^2,R_q)}\mathbb E\,\|\sin\Theta(\hat S,S)\|_F^2\ge c\,(R_q-d)\Big[\frac{\sigma^2}{n}\Big(d+\log\frac{(p-d)^{1-q/2}}{R_q-d}\Big)\Big]^{1-q/2}.
$$

(Condition 2 makes the logarithm's argument at least $1$; the term $d\ge1$ keeps the bracket positive.)
2. (upper bound in probability; Theorem 3.4) Let $\epsilon_n^2=2R_q\big(\frac{d+\log p}{n}\big)^{1-q/2}$. If $\hat S$ solves the $\ell_q$-constrained problem and, for the source's empirical-process constants $c_1,c_3$,

$$
\epsilon_n\le1,\qquad c_1\sqrt{\tfrac dn}\log n\,\lambda_1+c_3\epsilon_n(\log n)^{5/2}\lambda_{d+1}<\tfrac12(\lambda_d-\lambda_{d+1}),
$$

$$
c_3\epsilon_n(\log n)^{5/2}\lambda_{d+1}\le\big(\sqrt{\lambda_1\lambda_{d+1}}\big)^{1-q/2}(\lambda_d-\lambda_{d+1})^{q/2},\qquad c_3\epsilon_n^2(\log n)^{5/2}\lambda_{d+1}\le\big(\sqrt{\lambda_1\lambda_{d+1}}\big)^{2-q}(\lambda_d-\lambda_{d+1})^{-(1-q)},
$$

(conditions (3.2)–(3.5) of the preprint, (12)–(15) of the published version), then with probability at least $1-4/(n-1)-6\log n/n-p^{-1}$,

$$
\|\sin\Theta(\hat S,S)\|_F^2\le c\,R_q\Big[\frac{\sigma^2(d+\log p)}{n}\Big]^{1-q/2}.
$$

3. (comparison) Under Conditions 1–3 and $R_q^{2/(2-q)}\le p^{c'}$ for a constant $c'<1$, the rate in part 2 matches the lower bound in part 1 up to constants. Part 2 is a high-probability bound; the source's expected-risk version (Corollary 3.1) adds a term of order $d(\log n/n+1/p)$, and the comparison of expected minimax risks holds where that term is dominated.

## Expansion


The [row-sparse empirical estimator](row-sparse-empirical-pca-estimator.md) specifies the optimization problem used in the upper bound. Here $\|Z\|_{\psi_2}$ is the supremum over unit vectors $u$ of the infimum of all $C>0$ for which $\mathbb E\exp(\langle u,Z\rangle^2/C^2)\le 2$. The Gaussian models in the lower bound satisfy this convention: for a standard normal $G$, $\mathbb E\exp(G^2/4)=\sqrt{2}$. For the lower bound, the [local Stiefel Fano bound](local-stiefel-embedding-fano-bound.md) converts a separated family of frames into a risk bound; the remaining steps are the variable-selection and fixed-support packings and the embedding-radius choices that enforce the sparsity budget. For the upper bound, [trace curvature](top-eigenspace-trace-curvature.md) and the [variational sin θ inequality](variational-sin-theta-inequality.md) reduce the loss to a sample covariance fluctuation evaluated at the constrained solution. The localized empirical-process bounds and the peeling argument over projection distances remain to be supplied.

## Depends on

- [Davis–Kahan sin θ theorem with a population eigengap](../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/davis-kahan-sin-theta-theorem.md)
- [Row-sparse empirical principal subspace estimator](row-sparse-empirical-pca-estimator.md)

## Proof depends on

- [Davis–Kahan sin θ theorem with a population eigengap](../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/davis-kahan-sin-theta-theorem.md)
- [Fano bound for the local Stiefel embedding](local-stiefel-embedding-fano-bound.md)
- [Trace curvature at the leading eigenspace](top-eigenspace-trace-curvature.md)
- [Variational sin θ inequality for a competing subspace](variational-sin-theta-inequality.md)

## Sources

- V. Q. Vu and J. Lei, *Minimax sparse principal subspace estimation in high dimensions*, Annals of Statistics 41(6) (2013), Section 2.2, Conditions 1–3, Theorems 3.1, 3.2 and 3.4, and Corollary 3.1. <https://doi.org/10.1214/13-AOS1151>
- T. T. Cai, Z. Ma and Y. Wu, *Sparse PCA: optimal rates and adaptive estimation*, Annals of Statistics 41(6) (2013), optimal rates in the spiked model. <https://doi.org/10.1214/13-AOS1178>
