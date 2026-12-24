# Frobenius complexity of Mahalanobis weightings

For a real $D\times D$ weighting matrix $M$ with $D\ge 1$, set

$$
q(M)=\|M^\top M\|_F^2=\sum_{i,j=1}^D ((M^\top M)_{ij})^2.
$$

The size parameter of a nonempty class $\mathcal A$ of weightings is $d(\mathcal A)=\sup_{M\in\mathcal A}q(M)$, a supremum in $[0,+\infty]$. It is finite exactly when $q$ is bounded on $\mathcal A$, in particular when $\mathcal A\subseteq\mathcal M$, since then $q(M)=\sum_{i=1}^D\sigma_i(M)^4\le D$ for the singular values $\sigma_i(M)\le\sigma_{\max}(M)=1$.
The nested classes in the regularization criterion are

$$
\mathcal M^d=\{M\in\mathbb R^{D\times D}:q(M)\le d\},\qquad d=1,2,\ldots.
$$

For the unit spectral norm problem, the candidates at level $d$ are those $M\in\mathcal M$ in $\mathcal M^d$.
For a given population risk on $\mathcal M$, metric learning complexity at most $d$ means that some population minimizer belongs to $\mathcal M^d$: among ties the least complexity counts.
The index used in the proceedings penalty for $M\in\mathcal M$ is $d_M=\lceil q(M)\rceil$.

## Depends on

- [Mahalanobis weightings of unit spectral norm](mahalanobis-weighting-metrics.md)
- [Frobenius norm](../../../../Analysis/partial-differential-equations/elliptic-equations/hessian-estimates-for-the-equation/frobenius-norm.md)
- [Squared Frobenius norm](../../../../Probability/linear-models-multivariate/principal-component-analysis/frob-sq-eq-norm-sq.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)

## Proof depends on

None.

## Sources

- N. Verma and K. Branson, [*Sample Complexity of Learning Mahalanobis Distance Metrics*](https://proceedings.neurips.cc/paper_files/paper/2015/file/81c8727c62e800be708dbf37c4695dff-Paper.pdf), Advances in Neural Information Processing Systems 28 (2015), §4 and Lemma 5, p. 5 (optimal weightings and class parameter); Lemma 6 and Theorem 7, p. 6 (classes and proceedings index).
