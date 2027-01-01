# Trace loss from radial truncation

Let $d\ge 1$ be an integer and let $X$ be a centered random vector in $\mathbb R^d$ with finite fourth moment and covariance $\Sigma=\mathbb E[XX^\top]$. Use the Euclidean inner product $\langle\cdot,\cdot\rangle$ and norm $\|\cdot\|_2$. Assume that for some $L\ge 1$ and every $u\in\mathbb R^d$, $(\mathbb E|\langle X,u\rangle|^4)^{1/4}\le L(\mathbb E|\langle X,u\rangle|^2)^{1/2}$. For $\alpha>0$, define $Z$ to equal $X$ on $\{\|X\|_2\le\alpha\}$ and zero elsewhere, and let $\widetilde\Sigma=\mathbb E[ZZ^\top]$. With $\operatorname{Tr}$ denoting the sum of diagonal entries, there is a constant $C(L)>0$ depending only on $L$ such that

$$
0\le \operatorname{Tr}(\Sigma)-\operatorname{Tr}(\widetilde\Sigma)\le C(L)\frac{(\operatorname{Tr}(\Sigma))^2}{\alpha^2}.
$$

## Depends on

- [Covariance matrix of a random vector](../../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)

## Proof depends on

None.

## Sources

- S. Mendelson and N. Zhivotovskiy, Robust covariance estimation under $L_4$–$L_2$ norm equivalence, The Annals of Statistics 48(3) (2020), 1648–1664, doi:10.1214/19-AOS1862; arXiv:1809.10462v2, Section 2, equation (12) and the trace-loss calculation at the end of the proof of Lemma 2.1.
