# Exact nonnegative matrix factorization is NP-hard

Deciding whether a nonnegative matrix of rank $k$ has a nonnegative factorization with inner dimension $k$ is NP-hard, so exact nonnegative matrix factorization is intractable in general.

**Theorem (Vavasis).** Let EXACT NMF be the problem: given a nonnegative matrix $A\in\mathbb Q_{\ge0}^{m\times n}$ of rank $k$, decide whether there are nonnegative $W\in\mathbb R_{\ge0}^{m\times k}$ and $H\in\mathbb R_{\ge0}^{k\times n}$ with $A=WH$, i.e. whether the nonnegative rank of $A$ equals its rank. Then:

1. EXACT NMF is equivalent to the intermediate simplex problem: given polytopes $P\subseteq Q$ in $\mathbb R^{k-1}$ with $Q$ described by inequalities and $P$ by vertices, decide whether there is a simplex $T$ with $P\subseteq T\subseteq Q$;
2. EXACT NMF, with $k$ part of the input, is NP-hard;
3. consequently computing the nonnegative rank and finding a minimum-inner-dimension nonnegative factorization are NP-hard in general.

## Expansion


Normalize columns of $A$ to lie on an affine hyperplane and identify the column hull with a polytope $P$ inside the cone of the nonnegative orthant intersected with the column space, a polytope $Q$; a rank-$k$ nonnegative factorization corresponds to a simplex with $k$ vertices sandwiched between them. Prove NP-hardness of the intermediate simplex problem by reduction from a known NP-hard problem (via a construction encoding a satisfiability or partition instance into nested polytopes), and transfer it back to EXACT NMF.

The change-of-basis criterion isolates the sign constraints on a rank factorization, and the slack-matrix construction shows how a nested simplex yields nonnegative factors. The square gadget gives the two variable choices, while the vertex count in the 3-SAT construction isolates three vertices for each variable. What remains is to recover a nested simplex from nonnegative factors, justify the bounded outer-polytope formulation, and finish the reduction by proving that the variable choices satisfy the clauses exactly when a containing simplex exists.

## Depends on

- [Nonnegative rank of a matrix](../non-negative-matrix-factorization/nonneg-rank.md)

## Proof depends on

- [Nonnegative rank of a matrix](../non-negative-matrix-factorization/nonneg-rank.md)
- [Change-of-basis criterion for exact nonnegative matrix factorization](exact-nmf-change-of-basis.md)
- [A nested simplex gives an exact slack-matrix factorization](nested-simplex-slack-matrix-factorization.md)
- [Four points in a square admit exactly two nested triangles](two-choice-nested-triangle-gadget.md)
- [The 3-SAT simplex construction forces three vertices per variable](intermediate-simplex-variable-vertex-count.md)

## Sources

- S. A. Vavasis, *On the complexity of nonnegative matrix factorization*, SIAM Journal on Optimization 20(3) (2009), main theorems. <https://doi.org/10.1137/070709967>
