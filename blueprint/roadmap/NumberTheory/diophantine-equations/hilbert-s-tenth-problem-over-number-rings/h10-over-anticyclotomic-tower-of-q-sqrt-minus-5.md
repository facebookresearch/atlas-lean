# Hilbert's tenth problem is undecidable over the rings of integers of the anticyclotomic Z3-tower of Q(√−5)

Let $K = \mathbb{Q}(\sqrt{-5})$ and let $K_n$ be the $n$-th layer of the anticyclotomic $\mathbb{Z}_3$-extension of $K$. For every $n \ge 0$, $\mathbb{Z}$ is Diophantine over the ring of integers of $K_n$, so Hilbert's tenth problem over it is undecidable.

Let $K$ be an imaginary quadratic field and $p$ an odd prime. A $\mathbb{Z}_p$-*extension* of $K$ is an infinite Galois extension $K_\infty / K$ with $\operatorname{Gal}(K_\infty / K) \cong \mathbb{Z}_p$ as topological groups; its $n$-th layer is the subfield $K_n$ with $\operatorname{Gal}(K_n / K) \cong \mathbb{Z} / p^n \mathbb{Z}$, so $[K_n : K] = p^n$. The *anticyclotomic* $\mathbb{Z}_p$-extension is the unique $\mathbb{Z}_p$-extension of $K$ that is Galois over $\mathbb{Q}$ with non-abelian pro-dihedral Galois group over $\mathbb{Q}$. An extension of number fields $L / F$ is *integrally Diophantine* when $\mathcal{O}_F$ is a Diophantine subset of $\mathcal{O}_L$.

**Theorem (Ray–Weston).** Let $K = \mathbb{Q}(\sqrt{-5})$ and, for $n \ge 0$, let $K_n$ be the $n$-th layer of the anticyclotomic $\mathbb{Z}_3$-extension of $K$. Then for every $n \ge 0$, the extension $K_n / \mathbb{Q}$ is integrally Diophantine: $\mathbb{Z}$ is a Diophantine subset of $\mathcal{O}_{K_n}$. Consequently Hilbert's tenth problem over $\mathcal{O}_{K_n}$ is undecidable.

Conventions: the fields $K_n$ for $n > 0$ are totally imaginary, not abelian over $\mathbb{Q}$, with $3^n$ complex places, so earlier criteria do not cover them. The source proves a general theorem for an imaginary quadratic field $K$ and an odd prime $p$ split in $K$, under explicit conditions on a pair of $p$-congruent elliptic curves over $K$, and obtains this case from the curve $56b1$, which has rank $0$ over $K$, with the positive-rank partner $392c1$ (Section 5 of the source).

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Diophantine subsets of a ring](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The ring of p-adic integers](../../p-adic-numbers/p-adic-integers.md)
- [Topological group](../../../Topology/topological-groups/topological-group.md)

## Proof depends on

- [An elliptic curve that keeps its positive rank makes a ring of integers Diophantine in a larger one](rank-preserving-elliptic-curve-gives-diophantine.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Expansion

Since $K$ is imaginary quadratic, $\mathbb{Z}$ is Diophantine over $\mathcal{O}_K$ by Denef's work. By Shlapentokh's criterion it then suffices to find an elliptic curve $E$ over $K$ with $\operatorname{rank} E(K_n) = \operatorname{rank} E(K) > 0$ for all $n$. The source shows that this holds, for $p$ split in $K$, when $E$ has good ordinary reduction at the two primes above $p$, $\operatorname{rank} E(K) > 0$, the $p$-primary Selmer group of $E$ over the anticyclotomic $\mathbb{Z}_p$-extension is a cofinitely generated $\mathbb{Z}_p$-module, and its Iwasawa $\lambda$-invariant equals $\operatorname{rank} E(K)$. To produce such a curve of positive rank it uses the Iwasawa theory of congruences of Greenberg and Vatsal: a curve $E_2$ of positive rank that is $p$-congruent to a curve $E_1$ of rank $0$ with finite Selmer group inherits a controlled Selmer group over the tower. For $K = \mathbb{Q}(\sqrt{-5})$ and $p = 3$, the conditions are verified using the curve $56b1$ as the rank-zero partner. A good expansion links Denef's theorem that $\mathbb{Z}$ is Diophantine over the ring of integers of an imaginary quadratic field, the general Theorem 1.4 of the source, and the Iwasawa theory of congruences of Greenberg and Vatsal that it uses.

## Sources

- Anwesh Ray and Tom Weston, *Hilbert's tenth problem in anticyclotomic towers of number fields*, Trans. Amer. Math. Soc. 377 (2024), 3577–3597, https://doi.org/10.1090/tran/9147, read in the copy arXiv:2302.04157v2: the statement is Theorem 1.5 there, the general theorem is Theorem 1.4, and Shlapentokh's criterion is recalled as Theorem 1.2.
