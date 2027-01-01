# Testing matrix digit products entry by entry

Let $S$ be a ring whose elements have a computable encoding and let $P$ be a property of scalar sequences over $S$. Fix $k\ge 2$. Given square matrices $F_0,\ldots,F_{k-1}$ over $S$ of the same size, define

$$
F(n)=F_{n_0}\cdots F_{n_{s-1}},\qquad (n)_k=n_{s-1}\cdots n_0,
$$

using the standard expansion, so $F(0)=I$. Suppose a multi-stack machine takes **every** finite base-$k$ linear representation over $S$ as input. On a row $v$, digit matrices $M_0,\ldots,M_{k-1}$ and a column $w$ of compatible sizes, it decides whether $P$ holds for $n \mapsto v\,M(n)\,w$, where $M(n)$ is the digit-matrix product of $M_0,\ldots,M_{k-1}$. Then each of the following is decidable by a multi-stack machine, on input a size $d$ and $F_0,\ldots,F_{k-1}$:

- $P$ holds for every entry sequence $n \mapsto F(n)_{ij}$;
- $P$ holds for at least one of them.

## Expansion

Statement prerequisites:

- [The digit-matrix product of zero is the identity](k-digit-matrix-prod-zero.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

Proof prerequisites:

- [A linear representation bounds the span of the $k$-kernel](exists-fg-ge-span-k-kernel.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §1 (kernel containment), §1.4 (finite representations) and Lemma 3.4 with its proof.
