# The Galois group of $X^n - 1$ embeds in the unit group of $\mathbb{Z}/n\mathbb{Z}$

Let $n \ge 1$ be an integer and let $F$ be a [field](../../../Algebra/rings-and-fields/field.md) whose
characteristic does not divide $n$ (so the characteristic is $0$ or a prime $p$ with $p \nmid n$). Let $E$ be a
[splitting field](../../extensions-and-closure/splitting-field-existence.md) of $X^n - 1$ over $F$. Then:

1. $E$ contains a [primitive $n$-th root of unity](cyclotomic-polynomial.md), an element of order $n$ in $E^\times$;
2. for every primitive $n$-th root of unity $\zeta \in E$, $E = F[\zeta]$;
3. $E$ is [Galois](../galois-extension-characterization.md) over $F$; for each $\sigma \in \mathrm{Gal}(E/F)$ there
   is a class $i \in (\mathbb{Z}/n\mathbb{Z})^\times$ such that $\sigma(\xi) = \xi^i$ for every $\xi \in E$ with
   $\xi^n = 1$; and the map $\sigma \mapsto i$ is an injective
   [group homomorphism](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)

    $$\mathrm{Gal}(E/F) \to (\mathbb{Z}/n\mathbb{Z})^\times,$$

   where $(\mathbb{Z}/n\mathbb{Z})^\times$ is the group of [units](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
   of the ring $\mathbb{Z}/n\mathbb{Z}$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Every polynomial over a field has a splitting field](../../extensions-and-closure/splitting-field-existence.md), for the splitting field $E$
- [Cyclotomic polynomial](cyclotomic-polynomial.md), for primitive $n$-th roots of unity
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Four equivalent characterizations of finite Galois extensions](../galois-extension-characterization.md), for Galois extensions and $\mathrm{Gal}(E/F)$
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md), for $(\mathbb{Z}/n\mathbb{Z})^\times$
- [Multiplication-preserving maps and group homomorphisms](../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

- [A finite subgroup of the units of an integral domain is cyclic](../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md), for the group of $n$-th roots of unity in $E$
- [Four equivalent characterizations of finite Galois extensions](../galois-extension-characterization.md), as $E$ is the splitting field of the separable polynomial $X^n - 1$

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>,
  Chapter 5, section "Cyclotomic extensions", p. 64, Proposition 5.8 and its proof (pp. 64–65).
- Keith Conrad, *Cyclotomic extensions*, expository notes, PDF of 12 November 2025,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>, Lemma 2.1 and Theorem 2.3, p. 3, the same embedding
  for $K(\mu_n)/K$ when $T^n - 1$ is separable over $K$.
