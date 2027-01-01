# Relative operator K0

Let $A$ be a complex C-star algebra, possibly nonunital or zero. Use its
forced unitization $A^+$, with underlying vector space $\mathbb C\oplus A$,
even if $A$ has an identity.
Let $\epsilon_A:A^+\to\mathbb C$ send $(\lambda,a)$ to $\lambda$.
Write $(\epsilon_A)_*$ for the homomorphism of Grothendieck groups induced
by $V(\epsilon_A)$ on stable idempotent classes. Define

$$
K_0(A)=\ker\bigl(K_{00}(A^+)\xrightarrow{(\epsilon_A)_*}
                       K_{00}(\mathbb C)\bigr).
$$

Write $\iota_{A^+}$ for the canonical map into the group completion.
Representatives are differences $\iota_{A^+}([e])-\iota_{A^+}([f])$ of
stable idempotent classes over $A^+$ for which the entrywise scalar images
of $e$ and $f$ have the same class in $K_{00}(\mathbb C)$.

This relative kernel is required even when $A$ has no nonzero
projections. The Grothendieck group of $V(A)$ alone is not the definition
for an arbitrary nonunital algebra.

## Depends on

- [Possibly nonunital C-star algebras](../../cstar-foundations/cstar-algebra.md).
- [Forced unitization and coefficient inclusion](unitization-coefficient-inclusion.md).
- [Scalar projection from a unitization](../../commutative-algebras-and-constructions/unitization/fst-star-alg-hom.md).
- [Entrywise scalar projection](../../commutative-algebras-and-constructions/unitization/matrix-fst.md).
- [The map on stable idempotent classes](map-on-stable-idempotent-classes.md).
- [The Grothendieck group of stable idempotent classes](idempotent-grothendieck-group.md).
- [Induced map on group completions](../../../../Algebra/categories-of-algebraic-structures/groups-and-monoids/additive-universal-property-of-grothendieck-grou/map.md).
- [Kernel of a group homomorphism](../../../../GroupTheory/group-basics/group-homomorphism-kernel.md).

## Proof depends on

- [Induced map on a generator](../../../../Algebra/categories-of-algebraic-structures/groups-and-monoids/additive-universal-property-of-grothendieck-grou/map-of.md).

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*.

Edition, passage and scope details are recorded in the
[source inventory](../../../../../sources/functional-analysis-operator-k-foundations.md#relative-k0-scope).
