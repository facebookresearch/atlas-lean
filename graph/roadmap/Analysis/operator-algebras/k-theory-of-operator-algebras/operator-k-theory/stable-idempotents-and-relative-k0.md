# Stable idempotents and relative operator K0

Let $A$ be a possibly nonunital complex C-star algebra. Form the
algebraic direct limit $M_\infty(A)$ of all finite matrix algebras under
$x\mapsto\operatorname{diag}(x,0)$. It consists of finite-support infinite
matrices. The finite corners retain their C-star matrix norms.

Two idempotents $e,f$ are algebraically equivalent when there are
$x,y$ with

$$
 xy=e,\quad yx=f.
$$

The quotient $V(A)$ of the algebraic direct limit has zero class $[0]$
and addition by block sum in disjoint finite corners. This addition is well
defined and makes $V(A)$ a commutative monoid; cancellation is not assumed.

For C-star coefficients, the self-adjoint projection picture with
Murray–von Neumann equations $v^*v=p,\ vv^*=q$, stable padding and homotopy
has the same stable quotient.

For a unital C-star algebra $C$, write $K_{00}(C)$ for the
Grothendieck group of $V(C)$. For general $A$, let $A^+$ be the
forced complex unitization and let $\epsilon:A^+\to\mathbb C$ be its
scalar quotient. Define

$$
 K_0(A)=\ker\bigl(K_{00}(A^+)\xrightarrow{\epsilon_*}
                         K_{00}(\mathbb C)\bigr).
$$

A representative is a difference of stable idempotent classes whose
scalar images have the same Grothendieck class.

This relative kernel is required even when $A$ has no nonzero
projections. The Grothendieck group of $V(A)$ alone is not the definition
for an arbitrary nonunital algebra.

A nonunital star homomorphism $A\to B$ induces maps on forced
unitizations and on the relative kernels, respecting finite-corner maps
and algebraic equivalence.

## Depends on

- [Nonunital C-star algebras](../../cstar-foundations/cstar-algebra.md).
- [Coefficient inclusion into a unitization](unitization-coefficient-inclusion.md).
- [Map induced on unitizations](unitization-star-map.md).
- [Scalar character of unitization](../../c-star-algebra-constructions/unitization-of-c-algebras/the-scalar-projection-from-a-c-star-unitization/fst-star-alg-hom.md).
- [Matrix unitization map](../../c-star-algebra-constructions/matrix-c-algebras/unitization/matrix-unitization-map.md).
- [Finite-matrix zero-padding homomorphism](../matrix-amplification-padding-and-cuntz-folds/padding/zero-extend-star-alg-hom.md).

## Proof depends on

- [Tensor products and compact stabilization](cstar-tensor-products.md).
- [Projection comparison](../murray-von-neumann-equivalence-of-projections/exists-is-star-projection-is-conj-unitiz.md).
- [Compatibility of the positive-size padding system](../matrix-amplification-padding-and-cuntz-folds/positive-stage-directed-system.md).
- [Isometry of finite-matrix zero-padding](../matrix-amplification-padding-and-cuntz-folds/padding/zero-extend-star-alg-hom-isometry.md).

## Expansion

Build the finite-corner directed system and the actual $V(A)$ quotient,
then block addition and its descent. Construct group completion and the
relative kernel. Prove padding, projection and completed-stabilization
comparisons as separate results. Functoriality and the unital comparison
follow only after the defining quotient maps are fixed.

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*.

Edition, passage and scope details are recorded in the
[source inventory](../../../../../sources/functional-analysis-operator-k-foundations.md#relative-k0-scope).
