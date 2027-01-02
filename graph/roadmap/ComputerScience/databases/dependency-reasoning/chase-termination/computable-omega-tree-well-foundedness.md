# Well-foundedness of computable ω-trees is Π¹₁-complete

Write $\mathbb N^{<\omega}$ for the finite lists of natural numbers, including the empty list. An $\omega$-tree is a prefix-closed subset $T$ of $\mathbb N^{<\omega}$. A node $u\in T$ is a leaf if no list obtained by appending one natural number to $u$ belongs to $T$. In the coding used here the tree is computable if the total function $\chi_T:\mathbb N^{<\omega}\to\{0,1,2\}$ is computable, where

$$
\chi_T(u)=\begin{cases}
0 & \text{if }u\notin T,\\
1 & \text{if }u\in T\text{ is a leaf},\\
2 & \text{if }u\in T\text{ is not a leaf}.
\end{cases}
$$

In particular, the code decides leafhood as well as membership. An infinite branch is a function $f:\mathbb N\to\mathbb N$ whose prefix $f\upharpoonright n$ of length $n$ is in $T$ for every $n\in\mathbb N$. A tree is well founded if it has no infinite branch; the empty tree is well founded.

**Theorem.** Well-foundedness of computable $\omega$-trees presented by program indices for $\chi_T$ is $\Pi^1_1$-complete under computable many-one reductions. Hardness uses indices that compute valid tree codes.

## Depends on

- [The first universal level of the analytical hierarchy](analytical-hierarchy-pi11.md)

## Proof sketch

For membership, quantify over all $f:\mathbb N\to\mathbb N$ and require that some $f\upharpoonright n$ has code value zero. Validity of the program index is an arithmetical condition: the output must be total with the indicated range, its nonzero inputs must be prefix closed, and its distinction between leaves and nonleaves must agree with the immediate-child relation. Hardness is the computable-tree well-foundedness result stated in Lemma 36.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque, and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), Article 109 (PODS 2025), <https://doi.org/10.1145/3725246>. See [Appendix A.1, p. 18, Definition 35 and Lemma 36](https://arxiv.org/pdf/2505.16551v1#page=18); the latter cites Theorem 16 of Hartley Rogers, Jr., *Theory of Recursive Functions and Effective Computability* (1987 reprint).
- Used in the proof: [Rogers’s well-foundedness theorem for computable ω-trees](https://arxiv.org/pdf/2505.16551v1#page=18), restated as Lemma 36 in the source below.
