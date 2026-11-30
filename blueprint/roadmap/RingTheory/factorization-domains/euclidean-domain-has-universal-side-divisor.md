# A Euclidean domain in the classical sense that is not a field has a universal side divisor

Let $R$ be an [integral domain](../../Algebra/rings-and-fields/domain.md) that is not a [field](../../Algebra/rings-and-fields/field.md), and let $d \colon R \setminus \{0\} \to \mathbb{N}$ be a Euclidean function: for all $x, b \in R$ with $b \ne 0$ there are $q, r \in R$ with $x = bq + r$ and either $r = 0$ or $d(r) < d(b)$. Then there is an element $a \in R$, neither $0$ nor a [unit](../../GroupTheory/semigroups-and-monoids/ring-unit.md), such that every $x \in R$ is congruent modulo $a$ to $0$ or to a unit: there is $u \in R$ with $u = 0$ or $u$ a unit, and $a \mid x - u$. Such an element is called a universal side divisor. Any nonzero nonunit $a$ with $d(a)$ least among the nonzero nonunits has this property: dividing $x$ by $a$ leaves a remainder $r \equiv x$ modulo $a$ that is $0$ or has $d(r) < d(a)$, so $r$ is $0$ or a unit. For example $a = 2$ works in $\mathbb{Z}$ and $a = 1 + i$ works in the Gaussian integers $\mathbb{Z}[i]$.

This is the classical notion of a Euclidean domain, division with remainder measured by a function to $\mathbb{N}$, under which the source proves the result. A [Euclidean domain](euclidean-domain.md) in Mathlib's sense whose remainders are measured by such a function $d$ is of this kind, with $q = x / b$ and $r = x \bmod b$; the statement is not made for Mathlib's more general notion, whose well-founded relation need not come from a function to $\mathbb{N}$. This property is the standard tool for showing that a principal ideal domain is not Euclidean in the classical sense. It is an elective topic of the undergraduate route.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../Algebra/rings-and-fields/domain.md)
- [Field](../../Algebra/rings-and-fields/field.md)
- [Unit: an element with a two-sided inverse](../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Sources

- Keith Conrad, *Remarks about Euclidean domains*, expository notes, https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf, Definition 1.2, Theorem 5.18, Remark 5.19, Example 5.20 and Remark 5.21, for a Euclidean function with values in $\mathbb{N}$.
