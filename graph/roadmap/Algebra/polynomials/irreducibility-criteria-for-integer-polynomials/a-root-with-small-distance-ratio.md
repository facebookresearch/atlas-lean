# A root with a small distance ratio

Let $f\in\mathbb Z[X]$ and $a,b\in\mathbb Z$ satisfy $0<|f(a)|<|f(b)|$. Suppose $f=f_1\cdots f_s$ with $s\ge2$, where each $f_i\in\mathbb Z[X]$ has positive degree and is irreducible over $\mathbb Q$. Factors are counted with multiplicity. Let $q_{s-1}$ be the threshold for ratios of admissible divisors at $a,b$ with index $s-1$.

There is an index $i\in\{1,\ldots,s\}$ with $|f_i(b)|/|f_i(a)|\le q_{s-1}$ and a complex root $z$ of $f_i$ such that, for $m=\deg f_i$,

$$
\frac{|b-z|}{|a-z|}\le q_{s-1}^{1/m}.
$$

## Depends on

- [Threshold for ratios of admissible divisors](threshold-for-admissible-divisor-ratios.md)
- [Irreducible elements in a monoid](../../divisibility-and-gcd/irreducible-elements.md) in $\mathbb Q[X]$.
- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md) for the complex modulus.
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md) for the positive $m$-th root.

## Proof depends on

- [An irreducible factor with a small evaluation ratio](a-factor-with-small-evaluation-ratio.md)
- [Nonconstant complex polynomials have a root](../../zeros-of-polynomials/real-rooted-polynomials/roots-ne-zero-of-nat-degree-pos.md)
- [The factor theorem for a linear polynomial](../univariate-polynomial-arithmetic/factor-theorem.md) for repeated extraction of linear factors.
- Multiplicativity of the complex modulus and comparison of a finite product with a power.

## Expansion

Choose a factor with a small evaluation ratio. Split it over $\mathbb C$, counting repeated roots separately. Express the ratio at $b$ and $a$ as a product of distance ratios, checking that the leading coefficient and all denominators are nonzero. Compare the product with $q_{s-1}$ to select a root.

## Sources

- Anca Iuliana Bonciocat, Nicolae Ciprian Bonciocat, Yann Bugeaud, Mihai Cipu and Maurice Mignotte, [*Apollonius circles and the number of irreducible factors of polynomials*](https://www.ssmr.ro/bulletin/pdf/66-2/articol_1.pdf), *Bull. Math. Soc. Sci. Math. Roumanie* **66** (114) (2023), no. 2, 119–138, proof of Theorem 1, (2.1), the product formula between the displays and (2.2), p. 123.
