# Variational sin θ inequality for a competing subspace

**Lemma (Vu–Lei, Corollary 4.1).** Let $A$ be a real symmetric positive semidefinite $p\times p$ matrix whose eigenvalues in decreasing order satisfy $\Delta=\lambda_d(A)-\lambda_{d+1}(A)>0$ for $1\le d<p$. Let $P$ project orthogonally onto its leading $d$-dimensional eigenspace and let $Q$ project orthogonally onto another $d$-dimensional subspace. Let $B$ be a real symmetric $p\times p$ matrix, and let $g:\mathbb R^{p\times p}\to\mathbb R$. If $\operatorname{tr}(BP)-g(P)\le\operatorname{tr}(BQ)-g(Q)$, then

$$
\frac12\|P-Q\|_F^2\le
\frac{\operatorname{tr}\bigl((B-A)(Q-P)\bigr)-[g(Q)-g(P)]}{\Delta},
$$

where $\operatorname{tr}$ is the trace and $\|\cdot\|_F$ is the Frobenius norm. The objective comparison bounds the population trace deficit $\operatorname{tr}(A(P-Q))$ from above by the displayed numerator. Trace curvature then gives the inequality. In particular, the comparison does not require $Q$ to project onto an eigenspace of $B$.

## Proof depends on

- [Trace curvature at the leading eigenspace](top-eigenspace-trace-curvature.md)

## Sources

- V. Q. Vu and J. Lei, *Minimax sparse principal subspace estimation in high dimensions*, Annals of Statistics 41(6) (2013), §2.3, equation (2.6), p. 2911; §4.2, Corollary 4.1, equations (4.3)–(4.4) and discussion, pp. 2920–2921. <https://doi.org/10.1214/13-AOS1151>
