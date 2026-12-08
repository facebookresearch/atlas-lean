# Hasse–Minkowski theorem over number fields

A nondegenerate quadratic form over an arbitrary number field $K$ represents zero nontrivially over $K$ if and only if it represents zero nontrivially over every completion $K_v$ (both archimedean and non-archimedean).

**Theorem (Hasse–Minkowski over a number field).** Let $K$ be a number field and let $q \colon V \to K$ be a nondegenerate quadratic form on a finite-dimensional $K$-vector space $V$ of dimension $n \ge 1$. For each place $v$ of $K$, let $q_v$ be the base change of $q$ to the completion $K_v$. Then there exists a nonzero vector $x \in V$ with $q(x) = 0$ if and only if for every place $v$ of $K$ there exists a nonzero vector $x_v \in V \otimes_K K_v$ with $q_v(x_v) = 0$.

Equivalently, for every $a \in K^\times$, $q$ represents $a$ over $K$ if and only if $q_v$ represents $a$ over $K_v$ for every place $v$ of $K$ (applied to the nondegenerate form $q \perp \langle -a \rangle$). In projective terms, every smooth quadric hypersurface $Q \subset \mathbb{P}^{n-1}_K$ ($n \ge 3$) satisfies the Hasse principle: $Q(K) \ne \emptyset$ if and only if $Q(\mathbb{A}_K) \ne \emptyset$.

## Expansion

Extending the rational case $K = \mathbb{Q}$ to an arbitrary number field $K$ requires:

- local quadratic Hilbert symbols $(a, b)_v$ over arbitrary local fields $K_v$ and Hilbert's global reciprocity law $\prod_v (a, b)_v = 1$;
- the Hasse norm theorem for quadratic extensions $L/K$ (handling binary and ternary forms);
- the rank-$4$ global square-class density argument using Chebotarev's density theorem or Dirichlet's theorem in number fields;
- the inductive reduction from rank $n \ge 5$ to rank $n - 1$ via weak approximation in $K$.

## Depends on

- [Hasse–Minkowski theorem for zeros of rational quadratic forms](../../../quadratic-forms-sums-of-squares/hasse-minkowski/hasse-minkowski-for-zero.md)
- [Hasse norm theorem for cyclic extensions](../../../algebraic-number-theory/adeles-class-field-theory/hasse-norm-theorem.md)
- [Hasse principle for H² of the multiplicative group of a number field](../../../algebraic-number-theory/adeles-class-field-theory/reciprocity-law/hasse-principle-for-h2.md)

## Proof depends on

- [Hasse–Minkowski theorem for zeros of rational quadratic forms](../../../quadratic-forms-sums-of-squares/hasse-minkowski/hasse-minkowski-for-zero.md)
- [Hasse norm theorem for cyclic extensions](../../../algebraic-number-theory/adeles-class-field-theory/hasse-norm-theorem.md)
- [Chebotarev density theorem](../../../algebraic-number-theory/adeles-class-field-theory/chebotarev-density-theorem.md)

## Sources

- O. Timothy O'Meara, *Introduction to Quadratic Forms*, Grundlehren der mathematischen Wissenschaften 117, Springer, 1973, §66, Theorem 66:1, <https://doi.org/10.1007/978-3-642-62031-7>.
- T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67, American Mathematical Society, 2005, Chapter VI, §3, Theorem 3.1, <https://doi.org/10.1090/gsm/067>.
