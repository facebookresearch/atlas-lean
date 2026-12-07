# Minimum total cophenetic index of binary trees

This page answers one question. What is the smallest total cophenetic index that a rooted binary tree with $n$ leaves can have, written as an explicit expression in the binary decomposition of $n$?

**Setting.** The total cophenetic index $\Phi(T)$ of a rooted tree is the sum, over all pairs of leaves, of the depth of their lowest common ancestor. The depth of a node is the length of the path from the root to that node. The minimum total cophenetic index over rooted binary trees with $n$ leaves is attained by maximally balanced trees, and it satisfies a *divide-and-conquer dividing by a half* recurrence. Write the binary decomposition $n=\sum_{j=1}^{s_n}2^{q_j(n)}$ with $0\le q_1(n)<\dots<q_{s_n}(n)$. So $s_n$ is the number of 1's in the binary representation of $n$, and $q_{s_n}(n)=\lfloor\log_2n\rfloor$. Here $\lceil x\rceil$ and $\lfloor x\rfloor$ are the ceiling and the floor of $x$, and $\binom m2=m(m-1)/2$.

**Theorem (minimum total cophenetic index).** The minimum total cophenetic index $\Phi_n$ ($\Phi_n=\Phi_{\lceil n/2\rceil}+\Phi_{\lfloor n/2\rfloor}+\binom{\lceil n/2\rceil}2+\binom{\lfloor n/2\rfloor}2$, $\Phi_1=0$) over rooted binary trees with $n$ leaves is

$$\Phi_n=\binom n2-s_n\,n-\sum_{i=1}^{s_n}2^{q_i(n)-1}\big(q_i(n)-2i\big).$$

For example, $n=3=2^0+2^1$ gives $\Phi_3=3-6-(-\tfrac12\cdot2-3)=1$, the single cherry of the tree $((a,b),c)$. Also, $n=2^k$ gives $\Phi_n=\binom{2^k}2-2^k-2^{k-1}(k-2)$.

## Expansion

The total cophenetic index is additive over the two subtrees at the root, plus a term that counts what the root split adds: every pair of leaves on the same side gains one unit of LCA depth. The index is minimized by trees whose root splits are as even as possible, so the minimum satisfies the halving recurrence above. To solve it, unroll the recurrence along the binary expansion of $n$. This uses the source's general explicit solution (Section 2). That solution covers any recurrence $x_n=a\,x_{\lceil n/2\rceil}+a\,x_{\lfloor n/2\rfloor}+p$ with $a \ne 0$ and $p$ a polynomial in $\lceil n/2\rceil$ and $\lfloor n/2\rfloor$. It is expressed in terms of $q_j(n)$, the partial sums $M_i(n) = \sum_{j \ge i} 2^{q_j(n)}$, and Bernoulli numbers. No closed expression for $\Phi_n$ had been published before.

## Sources

- Tomás M. Coronado, Arnau Mir and Francesc Rosselló, "Explicit solution of divide-and-conquer dividing by a half recurrences with polynomial independent term", PLOS ONE 17 (2022), e0274448, <https://doi.org/10.1371/journal.pone.0274448>; numbering as in arXiv:2111.12313: Section 3, Example 8 (minimum total cophenetic index).
