# Cycles for a nonzero translator parameter

Let $q$ be a prime power and $n\ge1$ an integer. Let $K=\mathbb F_q$ and $E=\mathbb F_{q^n}$, with $K$ a subfield of $E$. Let $f:E\to K$, let $b\in K\setminus\{0,-1\}$, and let $\gamma\in E\setminus\{0\}$ be a $b$-linear translator of $f$. Define $F:E\to E$ by $F(x)=x+\gamma f(x)$.

Let $m$ be the multiplicative order of $1+b$ in $K^\times$, the multiplicative group of nonzero elements of $K$, and set

$$
N=q^n-\bigl|\{x\in E:f(x)=0\}\bigr|.
$$

Then $F$ is a permutation of $E$ whose moved points, the elements $x$ satisfying $F(x)\ne x$, form exactly $N/m$ disjoint nontrivial cycles, each of length $m$. If $N=0$, there are zero nontrivial cycles.

For every $u\in E$ with $f(u)\ne0$, the cycle containing $u$ is $(u_0,u_1,\ldots,u_{m-1})$. Its initial entry is $u_0=u$, and its other entries are

$$
u_k=u+B_k\gamma f(u),\qquad 1\le k<m,
$$

where, for each integer $k\ge1$,

$$
B_k=\frac{(1+b)^k-1}{b}\in K.
$$

## Depends on

- [The Galois field with pⁿ elements](../../finite-field-existence.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Linear translator](linear-translator.md)
- [When a linear translator gives a permutation](permutation-or-equal-fibers.md)
- [Fixed points of the translator map](fixed-points.md)
- [Iterates of the translator map](iterates.md)
- [Cycle: a nonidentity permutation whose moved points form one orbit](../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/cycle.md)
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Every permutation of a finite set is a product of disjoint cycles in exactly one way](../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/disjoint-cycle-decomposition.md)

## Proof depends on

- [When a linear translator gives a permutation](permutation-or-equal-fibers.md)
- [Fixed points of the translator map](fixed-points.md)
- [Iterates of the translator map](iterates.md)
- [The integer powers of a group element that equal the identity are the multiples of its order](../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)
- [Every permutation of a finite set is a product of disjoint cycles in exactly one way](../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/disjoint-cycle-decomposition.md)
- Kyureghyan, §2, Theorem 5(b) and its proof (p. 7).

## Sources

- Gohar M. Kyureghyan, *Constructing permutations of finite fields via linear translators*, *Journal of Combinatorial Theory, Series A* 118 (2011), 1052–1061. [Author's version, arXiv:0903.0743v2](https://arxiv.org/pdf/0903.0743v2), §2, Theorem 5(b), p. 7, and Lemma 4, equation (6), p. 6.
