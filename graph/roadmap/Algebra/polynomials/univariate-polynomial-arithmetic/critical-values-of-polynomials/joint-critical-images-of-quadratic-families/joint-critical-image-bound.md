# A uniform bound for the joint critical images of monic quadratics

Let $q$ be an odd prime power and let $r\ge2$. Take distinct monic quadratics $f_1,\ldots,f_r\in\mathbb F_q[X]$, written as

$$
f_i(X)=(X-b_i)^2+c_i,\qquad b_i,c_i\in\mathbb F_q.
$$

Thus $b_i$ is the critical point of $f_i$ and $f_i(b_i)=c_i$. Assume the family is **dynamically irreducible**: for every $n\ge1$ and every choice of indices $i_1,\ldots,i_n\in\{1,\ldots,r\}$, the polynomial $f_{i_1}\circ\cdots\circ f_{i_n}$ is irreducible over $\mathbb F_q$. Indices may repeat, and the maps in one word need not all be the same.

Include the initial critical values as well as their images under all nonempty words:

$$
J=\{c_j:1\le j\le r\}\ \cup\
\bigl\{(f_{i_1}\circ\cdots\circ f_{i_n})(c_j):
n\ge1,\quad 1\le i_1,\ldots,i_n,j\le r\bigr\}.
$$

Then the number of distinct field elements in $J$ satisfies

$$
|J|\le 4(\log q)^2\sqrt q,
$$

with the natural logarithm. The bound is uniform in the number $r$ of generators.

## Depends on

- [The Galois field with pⁿ elements](../../../../../FieldTheory/finite-fields/finite-field-existence.md) supplies the coefficient field of odd order, and [Polynomials in one variable over a semiring](../../polynomial-ring.md) supplies its univariate polynomial ring.
- [Composition of regular functions](../../../polynomial-maps-between-affine-spaces/comp.md) describes substitution, here of one univariate polynomial into another; [Irreducible elements in a monoid](../../../../divisibility-and-gcd/irreducible-elements.md) gives the factorization condition imposed on each resulting polynomial.
- [Finitely many critical values](../finite-set-of-critical-value.md) identifies critical values as images of zeros of the derivative; here $f_i'(X)=2(X-b_i)$, so each critical value is $c_i$.

## Proof depends on

- Lemma 1 (v2, p. 2), credited there to Ferraguti, Micheli and Schnyder, characterizes dynamic irreducibility of a family of irreducible monic quadratics by the nonsquareness of every positive-length word evaluated at each $c_j$.
- Lemma 2 (v2, pp. 7–8) ensures that two distinct monic quadratic generators give distinct polynomials for distinct words in those two generators.
- In §3 (v2, pp. 6–7), the Weil estimate bounds the absolute quadratic-character sum for a product of $m\ge1$ distinct length-$n$ word polynomials by $m2^n\sqrt q$, since the factors are distinct monic irreducibles of degree $2^n$.

## Expansion

Formalize the joint image set by including the empty word for evaluation but using only nonempty words for the irreducibility hypothesis, and establish the stated cardinality bound.

## Sources

- D. R. Heath-Brown and G. Micheli, [*Irreducible polynomials over finite fields produced by composition of quadratics*](https://doi.org/10.4171/rmi/1072), *Revista Matemática Iberoamericana* **35** (2019), no. 3, 847–855. Locators for [arXiv:1701.05031v2](https://arxiv.org/pdf/1701.05031v2): definition on p. 1, formula (1) and Lemma 1 on p. 2, Theorem 3 on p. 3, and its proof in §3 on pp. 6–8.
- Related: [First repetition among the critical images of a stable quadratic](https://github.com/facebookresearch/atlas-lean/blob/fc9b8c6b1a25b8908157427bda57ba6f1b90e8b9/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/critical-values-of-polynomials/stable-quadratic-critical-orbits/first-repetition-bound.md) is the Ostafe–Shparlinski bound for one map; it estimates a first-repeat index, not the cardinality of the family set $J$.
