# A matrix class beyond pseudo-copies and pseudo-transfers has an entry of absolute value at least two

Let $\mathcal{C}$ be a set of square integer matrices of positive dimension. Suppose it contains every identity matrix $I_d$, is closed under products of equal-sized matrices, and contains $\operatorname{diag}(A,I_r)$ for every $A\in\mathcal{C}$ and every positive integer $r$. Suppose also that $PAP^{-1}\in\mathcal{C}$ whenever $A\in\mathcal{C}$ and $P$ is a permutation matrix of the same size, meaning a $0$–$1$ matrix with exactly one $1$ in each row and column.

A square integer matrix is pseudo-copy if all its entries lie in $\{-1,0,1\}$ and each row has at most one nonzero entry. It is pseudo-transfer if all its entries lie in $\{-1,0,1\}$ and each column has at most one nonzero entry. If $\mathcal{C}$ contains a matrix that is not pseudo-copy and a matrix that is not pseudo-transfer (possibly the same matrix), then some $B\in\mathcal{C}$ of dimension $m$ has $|B_{ij}|\ge 2$ for some $1\le i,j\le m$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Michael Blondin and Mikhail Raskin, The Complexity of Reachability in Affine Vector Addition Systems with States, Logical Methods in Computer Science 17(3), 2021, doi:10.46298/lmcs-17(3:3)2021, arXiv:1909.02579v5, Section 3.2, Proposition 3.7 (p. 3:12); auxiliary Lemma A.1 in Appendix A.3 (pp. 3:29–3:31).
