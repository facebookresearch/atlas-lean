# Testing matrix digit products entry by entry

Let $S$ be a ring and let $P$ be a property of scalar sequences over $S$. Fix $k\ge 2$. Given square matrices $F_0,\ldots,F_{k-1}$ over $S$ of the same size, define

$$
F(n)=F_{n_0}\cdots F_{n_{s-1}},\qquad (n)_k=n_{s-1}\cdots n_0,
$$

using the standard expansion, so $F(0)=I$. Suppose a scalar algorithm takes **every** finite base-$k$ linear representation over $S$ as input. On a row $v$, digit matrices $M_0,\ldots,M_{k-1}$ and a column $w$ of compatible sizes, it halts and decides $P$ for the sequence they represent. Then one can decide whether $P$ holds for **all** fixed-entry sequences of $F(n)$, or instead whether it holds for **at least one** of them.

Here $k$-regularity uses Krenn and Shallit’s convention (§1): the $k$-kernel is **contained in** a finitely generated $S$-module of sequences. The algorithm must not require the kernel span itself to be finitely generated. Over $\mathbb Q$ the two conditions agree, since every subspace of a finite-dimensional vector space is finite-dimensional.

## Depends on

- [The digit-matrix product of zero is the identity](k-digit-matrix-prod-zero.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A linear representation bounds the span of the $k$-kernel](exists-fg-ge-span-k-kernel.md)

## Proof outline

For each row $i$ and column $j$, the scalar sequence $n\mapsto e_i^{\mathsf T}F(n)e_j$ is given by the original digit matrices with the two coordinate vectors as endpoints. This is a finite scalar representation, so the algorithm applies without a separate test on the kernel span. Apply it to each of the finitely many pairs $(i,j)$ and take the conjunction or disjunction of its answers, respectively. The pair stays fixed as $n$ varies.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §1 (kernel containment), §1.4 (finite representations) and Lemma 3.4 with its proof.
