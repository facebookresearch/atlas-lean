# Expansion of a determinant along a row

Let $R$ be a commutative ring, let $n$ be a natural number, let $A$ be an $(n+1)\times(n+1)$ matrix over $R$ whose rows and columns are indexed by $\{0,1,\ldots,n\}$, and let $i$ be a row index. Then

$$
\det A=\sum_{j=0}^{n}(-1)^{i+j}A_{ij}\det A^{(i,j)},
$$

where $A^{(i,j)}$ is the $n\times n$ matrix obtained from $A$ by deleting row $i$ and column $j$.
