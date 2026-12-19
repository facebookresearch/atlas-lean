# Spectral projectors of a square matrix

Let $A$ be an $n \times n$ complex matrix, acting on $\mathbb{C}^n$ by multiplication of columns, with distinct eigenvalues $\lambda_1, \dots, \lambda_p$, the distinct roots of its characteristic polynomial. For each $i$ let $l_i$ be the index of $\lambda_i$, the least $l$ such that $\operatorname{Null}(A - \lambda_i I)^{l}$ contains $\operatorname{Null}(A - \lambda_i I)^{k}$ for every $k$, and $M_i = \operatorname{Null}(A - \lambda_i I)^{l_i}$ its maximal generalized eigenspace. Then $\mathbb{C}^n = M_1 \oplus \dots \oplus M_p$, and the *spectral projector* $P_i$ of $A$ associated with $\lambda_i$ is the projector onto $M_i$ along $\bigoplus_{j \ne i} M_j$. Moreover:

1. $\operatorname{Ran}(P_i) = M_i$, $P_i^2 = P_i$, $P_i P_j = 0$ for $i \ne j$, and $\sum_{i=1}^p P_i = I$; any family of idempotents with these ranges, pairwise zero products and sum $I$ is this one.
2. If $A = XJX^{-1}$ with $X$ invertible and $J$ block diagonal with [Jordan blocks](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block.md) of positive sizes, then $l_i$ is the size of the largest block at $\lambda_i$, and $P_i = X \hat J_i X^{-1}$, where $\hat J_i$ is the diagonal matrix with $1$ in the columns of the blocks at $\lambda_i$ and $0$ elsewhere.
3. If $\lambda_i$ is a simple root of the characteristic polynomial, there are right and left eigenvectors $u$, $w$ for $\lambda_i$ with $w^* u = 1$, and $P_i = u w^*$ for every such pair.
4. $D_i = (A - \lambda_i I) P_i$ is nilpotent of index $l_i$: $l_i$ is the least positive $k$ with $D_i^k = 0$.

## Remarks

Saad (Section 1.8.2, equations (1.16)–(1.19), the uniqueness remark after (1.18), and Example 1.2) defines the index $l_i$ as the first integer with $\operatorname{Null}(A - \lambda_i I)^{l_i + 1} = \operatorname{Null}(A - \lambda_i I)^{l_i}$, equivalent to the definition above, and notes (Theorem 1.2) that no Jordan block at $\lambda_i$ is larger than $l_i$; item 2 adds that the largest has size exactly $l_i$. He writes $x = x_1 + \dots + x_p$ with $x_i \in M_i$ for the unique decomposition, with $P_i : x \mapsto x_i$. He calls $D_i$ the *nilpotent* associated with $\lambda_i$.

## Sources

- Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM, 2011, Section 1.8.2, Theorem 1.2, equations (1.16)–(1.19), the uniqueness remark after (1.18), and Example 1.2. <https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf>
