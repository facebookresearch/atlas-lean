# Return time for a zero translator parameter

Let $q$ be a prime power and $n\ge1$ an integer. Let $K=\mathbb F_q$ and $E=\mathbb F_{q^n}$, with $K$ a subfield of $E$. Let $p$ be the characteristic of $E$. Let $f:E\to K$ and let $\gamma\in E\setminus\{0\}$ be a $0$-linear translator of $f$. Define the permutation $F:E\to E$ by $F(x)=x+\gamma f(x)$. For each integer $k\ge1$, let $F^k$ denote its $k$-fold composition with itself.

For every $u\in E$ with $f(u)\ne0$, the least positive integer $k$ for which $F^k(u)=u$ is $p$. Equivalently,

$$
F^p(u)=u,\qquad F^k(u)\ne u\quad\text{for every integer }1\le k<p.
$$

## Depends on

- [The Galois field with pⁿ elements](../../finite-field-existence.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Linear translator](linear-translator.md)
- [When a linear translator gives a permutation](permutation-or-equal-fibers.md)
- [Fixed points of the translator map](fixed-points.md)
- [Iterates of the translator map](iterates.md)
- [Characteristic of a field](../../../extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)

## Proof depends on

- [When a linear translator gives a permutation](permutation-or-equal-fibers.md)
- [Iterates of the translator map](iterates.md)
- [Cycles for a zero translator parameter](cycles-zero-parameter.md)
- [Cycle: a nonidentity permutation whose moved points form one orbit](../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/cycle.md)

## Sources

- Gohar M. Kyureghyan, *Constructing permutations of finite fields via linear translators*, *Journal of Combinatorial Theory, Series A* 118 (2011), 1052–1061. [Author's version, arXiv:0903.0743v2](https://arxiv.org/pdf/0903.0743v2), §2, Lemma 4, equation (6), p. 6, and Theorem 5(a), p. 7 (return-time consequence).
