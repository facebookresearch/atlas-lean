
# A block recursive equilibrium exists

In the [economy with directed search on the job and dynamic contracts](directed-search-on-the-job-with-dynamic-contracts.md), there exists a block recursive equilibrium.

## Depends on

- [Directed search on the job with dynamic contracts](directed-search-on-the-job-with-dynamic-contracts.md)

## Proof depends on

- [Schauder–Tychonoff fixed-point theorem](../../../../Analysis/fixed-point-theory/schauder-tychonoff-fixed-point-theorem/schauder-tychonoff-fixed-point-theorem.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- with the bounds $\bar B_J = 1/\underline\upsilon'$, $\underline B_J = 1/\bar\upsilon'$ and $-\underline J = \bar J$ chosen as in the source's (5.2), the set $\mathcal J$ is a nonempty, bounded, closed and convex subset of the bounded continuous functions on $X \times Y \times Z$ with the sup norm (proof obligation);
- for $J \in \mathcal J$, the tightness $\theta(x, y) = q^{-1}(k/J(x, y, z_0))$ where $J(x, y, z_0) \ge k$ and $0$ otherwise is the unique solution of the tightness condition and depends on $\psi$ only through $y$; the resulting $R$, $m$ and $U$ depend only on $y$, are Lipschitz in $V$, $m$ is unique by strict concavity of the search problem, and all are continuous in $J$ (proof obligation);
- the update $TJ$, the right side of the contract problem with these functions, depends only on $y$, belongs to $\mathcal J$ (bi-Lipschitz in $V$ with the bounds above, bounded by $\underline J$ and $\bar J$, and concave in $V$ because of the lottery), is continuous in $J$, and the family $T(\mathcal J)$ is equicontinuous (proof obligation);
- by the Arzelà–Ascoli theorem, $T(\mathcal J)$ is relatively compact; the closed convex hull $K$ of $T(\mathcal J)$ is a compact convex subset of $\mathcal J$ mapped into itself by $T$, so $T$ has a fixed point $J^*$ by Schauder's theorem, and $J^*$ with the functions computed from it is a block recursive equilibrium (proof obligation).

## Sources
- G. Menzio and S. Shi, "Block recursive equilibria for stochastic models of search on the job", *Journal of Economic Theory* 145(4):1453–1494, 2010, <https://doi.org/10.1016/j.jet.2009.10.016> (version read: the publisher's typeset accepted article, marked "article in press"): Section 5, Lemma 5.1 with the bounds (5.2), Lemma 5.2 and Theorem 5.3 with its proof (pp. 22–23), which applies Schauder's theorem in the form of Stokey and Lucas, Theorem 17.4; Section 4 for the properties of $\theta$, $R$, $m$ and $U$; and Appendix A for the properties of $\mathcal J$. The Arzelà–Ascoli step and the closed convex hull are this page's route to the compact convex set the linked theorem needs.
