# Change-of-basis criterion for exact nonnegative matrix factorization

**Theorem (Vavasis, §2, from the proof of Theorem 1).** Let $A$ be a nonnegative real $m\times n$ matrix of rank $k\ge 1$, and fix a factorization $A=W_0H_0$ with $W_0\in\mathbb R^{m\times k}$ and $H_0\in\mathbb R^{k\times n}$, both of rank $k$. Then $A$ admits a nonnegative factorization of inner dimension $k$ if and only if there is an invertible $Q\in\mathbb R^{k\times k}$ for which both $W_0Q^{-1}$ and $QH_0$ are entrywise nonnegative.

## Proof

If $A=WH$ is such a factorization, both factors have rank $k$. The columns of $W$ and $W_0$ span the column space of $A$, and the rows of $H$ and $H_0$ span its row space. Thus $W=W_0R$ and $H=QH_0$ for invertible $k\times k$ matrices $R$ and $Q$. Applying a left inverse of $W_0$ and a right inverse of $H_0$ to $W_0RQH_0=W_0H_0$ gives $RQ=I_k$. Hence $R=Q^{-1}$. Conversely, the proposed nonnegative factors multiply to $W_0H_0$.

## Sources

- S. A. Vavasis, *On the complexity of nonnegative matrix factorization*, SIAM Journal on Optimization 20(3) (2009), §2, proof of Theorem 1 ([arXiv v2](https://arxiv.org/pdf/0708.4149v2), p. 3). <https://doi.org/10.1137/070709967>
