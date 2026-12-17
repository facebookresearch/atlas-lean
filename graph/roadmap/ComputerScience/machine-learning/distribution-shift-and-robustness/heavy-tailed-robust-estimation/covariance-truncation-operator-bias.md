# Operator-norm bias of radially truncated outer products

Let $d\ge 1$ be an integer and let $X$ be a centered random vector in $\mathbb R^d$ with finite fourth moment and covariance $\Sigma=\mathbb E[XX^\top]$. Use the Euclidean inner product $\langle\cdot,\cdot\rangle$ and norm $\|\cdot\|_2$. Suppose $L\ge 1$ and $(\mathbb E|\langle X,u\rangle|^4)^{1/4}\le L(\mathbb E|\langle X,u\rangle|^2)^{1/2}$ for all $u\in\mathbb R^d$. For $\alpha>0$, let $Z=X$ when $\|X\|_2\le\alpha$ and $Z=0$ otherwise, and put $\widetilde\Sigma=\mathbb E[ZZ^\top]$. Write $\operatorname{Tr}(A)$ for the sum of the diagonal entries of $A$ and $\|A\|_{\mathrm{op}}=\sup_{\|u\|_2=1}\|Au\|_2$. There is a constant $C(L)>0$ depending only on $L$ such that

$$
\|\widetilde\Sigma-\Sigma\|_{\mathrm{op}}\le C(L)\frac{\|\Sigma\|_{\mathrm{op}}\operatorname{Tr}(\Sigma)}{\alpha^2}.
$$

## Depends on

- [Covariance matrix of a random vector](../../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)

## Proof depends on

None.

## Sources

- S. Mendelson and N. Zhivotovskiy, Robust covariance estimation under $L_4$–$L_2$ norm equivalence, The Annals of Statistics 48(3) (2020), 1648–1664, doi:10.1214/19-AOS1862; arXiv:1809.10462v2, Section 2, equation (12) and Lemma 2.1, equation (13).
