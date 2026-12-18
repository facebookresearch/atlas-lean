# Cycles for a zero translator parameter

Let $q$ be a prime power and $n\ge1$ an integer. Let $K=\mathbb F_q$ and $E=\mathbb F_{q^n}$, with $K$ a subfield of $E$. Let $p$ be the characteristic of $E$. Let $f:E\to K$ and let $\gamma\in E\setminus\{0\}$ be a $0$-linear translator of $f$. Define $F:E\to E$ by $F(x)=x+\gamma f(x)$, and set

$$
N=q^n-\bigl|\{x\in E:f(x)=0\}\bigr|.
$$

Then $F$ is a permutation of $E$ whose moved points, the elements $x$ satisfying $F(x)\ne x$, form exactly $N/p$ disjoint nontrivial cycles, each of length $p$. If $N=0$, there are zero nontrivial cycles.

For every $u\in E$ with $f(u)\ne0$, the cycle containing $u$ is $(u_0,u_1,\ldots,u_{p-1})$, where

$$
u_k=u+(k\cdot1_K)\gamma f(u),\qquad 0\le k<p.
$$

Here $k$ is an integer, $1_K$ is the multiplicative identity of $K$, and $k\cdot1_K$ is its sum with itself $k$ times, with $0\cdot1_K=0$.

## Depends on

- [The Galois field with pⁿ elements](../../finite-field-existence.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Linear translator](linear-translator.md)
- [When a linear translator gives a permutation](permutation-or-equal-fibers.md)
- [Fixed points of the translator map](fixed-points.md)
- [Cycle: a nonidentity permutation whose moved points form one orbit](../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/cycle.md)
- [Every permutation of a finite set is a product of disjoint cycles in exactly one way](../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/disjoint-cycle-decomposition.md)
- [Characteristic of a field](../../../extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)

## Proof depends on

- [When a linear translator gives a permutation](permutation-or-equal-fibers.md)
- [Fixed points of the translator map](fixed-points.md)
- [Iterates of the translator map](iterates.md)
- [Every permutation of a finite set is a product of disjoint cycles in exactly one way](../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/disjoint-cycle-decomposition.md)
- Kyureghyan, §2, Theorem 5(a) and its proof (p. 7).

## Sources

- Gohar M. Kyureghyan, *Constructing permutations of finite fields via linear translators*, *Journal of Combinatorial Theory, Series A* 118 (2011), 1052–1061. [Author's version, arXiv:0903.0743v2](https://arxiv.org/pdf/0903.0743v2), §2, Theorem 5(a), p. 7.
