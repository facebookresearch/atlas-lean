# Reciprocal subsequences recover a PCP solution

Let $((u_1,v_1),\ldots,(u_n,v_n))$ be a Post correspondence instance with $n\ge 1$ and all words nonempty over a finite alphabet. Let $I=(i_1,\ldots,i_k)$ and $J=(j_1,\ldots,j_m)$ be finite index sequences with entries in $\{1,\ldots,n\}$ and $k\ge 1$. Put $V(I)=v_{i_1}\cdots v_{i_k}$ and $U(J)=u_{j_1}\cdots u_{j_m}$. Suppose each of $I$ and $J$ is a subsequence of the other, and each of $V(I)$ and $U(J)$ is a subsequence of the other. Here a subsequence is obtained by deleting zero or more positions while keeping the remaining entries in order. Then $I=J$ and $V(I)=U(J)$: the two embeddings in each comparison use every position, because the compared sequences have equal finite lengths. In particular, $I$ is a nonempty solution of the Post correspondence instance.

## Depends on

- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla, Mohamed Faouzi Atig, Adwait Godbole, Shankara Narayanan Krishna and Viktor Vafeiadis, "The Decidability of Verification under PS 2.0", ESOP (2021), doi:10.1007/978-3-030-72019-3_1; arXiv:2007.09944v5, Section 3, proof of Theorem 3.1, pp. 1:11–1:12 (equality of the two index streams and of the two concatenated letter streams).
