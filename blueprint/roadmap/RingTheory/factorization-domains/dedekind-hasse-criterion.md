# Dedekind–Hasse criterion for principal ideal domains

Let $R$ be an integral domain and $N \colon R \setminus \{0\} \to \mathbb{N}$ a function with the following property: for all nonzero $x, y \in R$ such that $y$ does not divide $x$, there are $a, b \in R$ with $ax + by \ne 0$ and $N(ax + by) < N(y)$. Then every ideal of $R$ is principal, so $R$ is a [principal ideal domain](principal-ideal-ring.md).

The proof modifies the proof that a Euclidean domain is a principal ideal domain: in a nonzero ideal $I$ choose $y \in I \setminus \{0\}$ with $N(y)$ least; if some $x \in I$ were not divisible by $y$, the element $ax + by$ of $I$ would be nonzero with $N(ax + by) < N(y)$. An integral domain with a Euclidean function $d \colon R \setminus \{0\} \to \mathbb{N}$ satisfies the hypothesis for $N = d$, with $a = 1$ and $b = -q$ where $q$ is the quotient of $x$ by $y$, since $y \nmid x$ makes the remainder $x - qy$ nonzero; the criterion also applies to rings that are not Euclidean. It is an elective topic of the undergraduate route.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../Algebra/rings-and-fields/domain.md)
- [Principal ideal ring and principal ideal domain](principal-ideal-ring.md)

## Proof depends on

- [Ideal of a ring](../commutative-rings/ideal.md)

## Sources

- Keith Conrad, *Remarks about Euclidean domains*, expository notes, https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf, the argument of the proof of Theorem 5.22, first method, where this condition is stated for one ring and shown to imply the principal ideal property by a slight modification of the proof that a Euclidean domain is a principal ideal domain; the criterion above is that argument for a general integral domain.
