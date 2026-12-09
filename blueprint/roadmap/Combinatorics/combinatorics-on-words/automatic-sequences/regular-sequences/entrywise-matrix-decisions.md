# Testing matrix digit products entry by entry

Let $S$ be a ring and let $P$ be a property of scalar sequences over $S$. Fix $k\ge 2$. Given square matrices $F_0,\ldots,F_{k-1}$ over $S$ of the same size, define

$$
F(n)=F_{n_0}\cdots F_{n_{s-1}},\qquad (n)_k=n_{s-1}\cdots n_0,
$$

using the standard expansion, so $F(0)=I$. Extend $P$ to matrix sequences by requiring it of **all** fixed-entry sequences, or instead by requiring it of **at least one** fixed-entry sequence. Under either extension, a decision algorithm for $P$ on $k$-regular sequences presented by linear representations yields a decision algorithm for $P$ on these matrix sequences.

## Depends on

- [The digit-matrix product of zero is the identity](k-digit-matrix-prod-zero.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A linear representation bounds the span of the $k$-kernel](exists-fg-ge-span-k-kernel.md)

## Proof outline

For each row $i$ and column $j$, the scalar sequence $n\mapsto e_i^{\mathsf T}F(n)e_j$ is given by the original digit matrices with the two coordinate vectors as endpoints. Apply the scalar algorithm once to each of these finitely many representations. Take the conjunction of its answers for the universal extension, or their disjunction for the existential one. The pair $(i,j)$ stays fixed as $n$ varies.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §1.4 and Lemma 3.4 with its proof.
