# Left Ore condition and skew field of fractions

A non-commutative domain $A$ embeds into a left skew field of fractions $\{a^{-1} b : a \in A \setminus \{0\},\, b \in A\}$ if and only if $A$ satisfies the left Ore condition; every skew-polynomial ring $K[\partial; \sigma, \delta]$ over a division ring $K$ with injective $\sigma$ admits right division and is a left Ore domain.

Let $A$ be a (not necessarily commutative) unital domain ($a b = 0 \implies a = 0 \text{ or } b = 0$). Say that $A$ satisfies the **left Ore condition** if for all nonzero $a, b \in A$ there exist nonzero $u, v \in A$ such that $u a = v b$.

1. **Ore's Localization Theorem (1931):** $A$ embeds into a division ring $Q$ whose elements all take the form $a^{-1} b$ ($a \in A \setminus \{0\}$, $b \in A$) if and only if $A$ satisfies the left Ore condition. When it holds, $Q$ is unique up to $A$-algebra isomorphism.
2. **Euclidean division and left Ore property for univariate Ore rings:** Let $K$ be a division ring, $\sigma : K \to K$ an injective ring endomorphism, and $\delta : K \to K$ a left $\sigma$-derivation. Then for all $P, Q \in K[\partial; \sigma, \delta]$ with $Q \neq 0$, there exist unique $U, R \in K[\partial; \sigma, \delta]$ such that

$$
P = U Q + R \qquad \text{with } R = 0 \text{ or } \deg R < \deg Q.
$$

Because matching the leading term of $U Q$ to $P$ (for $p = \deg P \ge q = \deg Q$) solves $u \cdot \sigma^{p - q}(\operatorname{lc}(Q)) = \operatorname{lc}(P)$, this right-division algorithm requires only that $\sigma$ be injective; it implies that $K[\partial; \sigma, \delta]$ is a left principal ideal domain, satisfies the left Ore condition (every pair of nonzero elements admits a nonzero least common left multiple), and embeds in a left skew field of fractions $K(\partial; \sigma, \delta)$. By contrast, left division $P = Q U + R$ solves $\operatorname{lc}(Q)\, \sigma^q(u) = \operatorname{lc}(P)$ via $\sigma^{-q}$, so it additionally requires $\sigma$ to be bijective (an automorphism of $K$).

## Depends on

- [Univariate skew-polynomial Ore ring](skew-polynomial-ore-ring.md)

## Proof depends on

- [The left Ore test in a ring without zero divisors](../../../Algebra/associative-algebras/embedding-domains-in-skew-fields/ore-localization-of-rings/criterion-without-zero-divisors.md) — supplies Ore data for nonzero denominators.
- [The numerator homomorphism into a left Ore localization](../../../Algebra/associative-algebras/embedding-domains-in-skew-fields/ore-localization-of-rings/numerator-map.md) — gives the homomorphism from the domain to its localization.
- [Left regular denominators make the numerator map injective](../../../Algebra/associative-algebras/embedding-domains-in-skew-fields/ore-localization-of-rings/injective-numerator-map.md) — makes this homomorphism an embedding.
- [Univariate skew-polynomial Ore ring](skew-polynomial-ore-ring.md)

## Sources

- Ø. Ore, "Linear equations in non-commutative fields," *Ann. of Math.* (2) 32 (1931), 463–477 (Theorem 1), <https://doi.org/10.2307/1968245>.
- Ø. Ore, "Theory of non-commutative polynomials," *Ann. of Math.* (2) 34 (1933), 480–508 (§1–§2), <https://doi.org/10.2307/1968173>.
- M. Bronstein and M. Petkovšek, "An introduction to pseudo-linear algebra," *Theoret. Comput. Sci.* 157 (1996), 3–33 (§2, Theorem 2.1), <https://doi.org/10.1016/0304-3975(95)00173-5>.
