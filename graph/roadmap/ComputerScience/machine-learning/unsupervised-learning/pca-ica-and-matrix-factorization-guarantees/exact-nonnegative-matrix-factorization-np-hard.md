# Exact nonnegative matrix factorization is NP-hard

Deciding whether a nonnegative matrix of rank $k$ has a nonnegative factorization with inner dimension $k$ is NP-hard, so exact nonnegative matrix factorization is intractable in general.

**Theorem (Vavasis).** Let EXACT NMF be the problem: given a nonnegative matrix $A\in\mathbb Q_{\ge0}^{m\times n}$ of rank $k$, decide whether there are nonnegative $W\in\mathbb R_{\ge0}^{m\times k}$ and $H\in\mathbb R_{\ge0}^{k\times n}$ with $A=WH$, i.e. whether the nonnegative rank of $A$ equals its rank. Then:

1. EXACT NMF is equivalent to the intermediate simplex problem: given polytopes $P\subseteq Q$ in $\mathbb R^{k-1}$ with $Q$ described by inequalities and $P$ by vertices, decide whether there is a simplex $T$ with $P\subseteq T\subseteq Q$;
2. EXACT NMF, with $k$ part of the input, is NP-hard;
3. consequently computing the nonnegative rank and finding a minimum-inner-dimension nonnegative factorization are NP-hard in general.

## Expansion

Normalize columns of $A$ to lie on an affine hyperplane and identify the column hull with a polytope $P$ inside the cone of the nonnegative orthant intersected with the column space, a polytope $Q$; a rank-$k$ nonnegative factorization corresponds to a simplex with $k$ vertices sandwiched between them. Prove NP-hardness of the intermediate simplex problem by reduction from a known NP-hard problem (via a construction encoding a satisfiability or partition instance into nested polytopes), and transfer it back to EXACT NMF.

## Depends on

- [Nonnegative rank of a matrix](../non-negative-matrix-factorization/nonneg-rank.md)

## Proof depends on

- [Nonnegative rank of a matrix](../non-negative-matrix-factorization/nonneg-rank.md)

## Sources

- S. A. Vavasis, *On the complexity of nonnegative matrix factorization*, SIAM Journal on Optimization 20(3) (2009), main theorems. <https://doi.org/10.1137/070709967>
