# A Euclidean domain that is not a field has a universal side divisor

Let $R$ be a [Euclidean domain](euclidean-domain.md) that is not a [field](../../Algebra/rings-and-fields/field.md). Then there is an element $a \in R$, neither $0$ nor a [unit](../../GroupTheory/semigroups-and-monoids/ring-unit.md), such that every $x \in R$ is congruent modulo $a$ to $0$ or to a unit: there is $u \in R$ with $u = 0$ or $u$ a unit, and $a \mid x - u$. Such an element is called a universal side divisor. Any nonzero nonunit $a$ that is minimal among the nonzero nonunits for the well-founded relation of $R$ has this property, because the remainder of $x$ on division by $a$ precedes $a$ and therefore is $0$ or a unit. For example $a = 2$ works in $\mathbb{Z}$ and $a = 1 + i$ works in the Gaussian integers $\mathbb{Z}[i]$.

The source proves this for a Euclidean function $d$ with values in $\mathbb{N}$, taking $a$ with $d(a)$ least among the nonzero nonunits; the same argument applies to the well-founded relation of the linked definition. This property is the standard tool for showing that a principal ideal domain is not Euclidean. It is an elective topic of the undergraduate route.

## Depends on

- [Euclidean domain](euclidean-domain.md)
- [Field](../../Algebra/rings-and-fields/field.md)
- [Unit: an element with a two-sided inverse](../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [Euclidean domain](euclidean-domain.md): the division identity $x = a \cdot (x / a) + (x \bmod a)$ and the well-founded relation, whose nonempty subsets have minimal elements.

## Sources

- Keith Conrad, *Remarks about Euclidean domains*, expository notes, https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf, Theorem 5.18, Remark 5.19, Example 5.20 and Remark 5.21.
