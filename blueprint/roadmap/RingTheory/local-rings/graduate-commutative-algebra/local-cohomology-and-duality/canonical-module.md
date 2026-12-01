# Canonical module of a Noetherian local ring

Let $(A, \mathfrak m, \kappa)$ be a Noetherian local ring of dimension $d$ and $E$ an
[injective hull](injective-hull.md) of $\kappa$. A *canonical module* of $A$ is a finitely
generated $A$-module $K$ with

$$
\operatorname{Hom}_A(K, E) \cong H^d_{\mathfrak m}(A),
$$

the top [local cohomology](local-cohomology.md) of $A$.

## Expansion

A good expansion of this node links, under Depends on, each notion its statement is built from that has no page of its own: Noetherian rings; local rings.

## Depends on

- [Injective hull of a module](injective-hull.md)
- [Local cohomology of a module](local-cohomology.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Krull dimension of a commutative semiring](../../krull-dimension/krull-dimension.md)
- [Dualizing complex of a Noetherian ring](dualizing-complex.md)

## Proof depends on

- [Local duality theorem](matlis-and-local-duality.md)
- [Matlis duality](matlis-duality.md)

## Remarks

- When $A$ has a normalized [dualizing complex](dualizing-complex.md) $\omega_A^\bullet$, the dualizing module
  $\omega_A = H^{-d}(\omega_A^\bullet)$ is a canonical module; unlike the dualizing module, the definition makes
  sense without a dualizing complex (Stacks Section 47.19).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.19 (Dualizing modules), <https://stacks.math.columbia.edu/tag/0DW3>.
- J. Jeffries, *Math 615: Local Cohomology*, lecture notes, University of Michigan, Winter 2018, Chapter 4, Definition 4.23 (for Cohen–Macaulay rings), <https://jack-jeffries.github.io/UM/LCnotes.pdf>.
