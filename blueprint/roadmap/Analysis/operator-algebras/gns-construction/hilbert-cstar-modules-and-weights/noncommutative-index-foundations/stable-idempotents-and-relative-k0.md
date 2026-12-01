# Stable idempotents and relative operator K0

Let \(A\) be a possibly nonunital complex C-star algebra. Form the
algebraic direct limit \(M_\infty(A)\) of all finite matrix algebras under
\(x\mapsto\operatorname{diag}(x,0)\). It consists of finite-support infinite
matrices. The finite corners retain their C-star matrix norms.

Two idempotents \(e,f\) are algebraically equivalent when there are
\(x,y\) with
\[
 xy=e,\quad yx=f.
\]
Take this equivalence on the actual algebraic direct limit. Its quotient
\(V(A)\) has zero class \([0]\) and addition by block sum, using disjoint
finite corners. Well-definedness and the commutative-monoid laws belong to
this construction; cancellation is not assumed.

For C-star coefficients, comparison with self-adjoint projections must be
proved. The Murray–von Neumann equations \(v^*v=p,\ vv^*=q\), stable
padding, and homotopy pictures must give the same quotient before one
picture replaces another.

For a unital C-star algebra \(C\), write \(K_{00}(C)\) for the
Grothendieck group of \(V(C)\). For general \(A\), let \(A^+\) be the
forced complex unitization and let \(\epsilon:A^+\to\mathbb C\) be its
scalar quotient. Define
\[
 K_0(A)=\ker\bigl(K_{00}(A^+)\xrightarrow{\epsilon_*}
                         K_{00}(\mathbb C)\bigr).
\]
A representative is a difference of stable idempotent classes whose
scalar images have the same Grothendieck class.

This relative kernel is required even when \(A\) has no nonzero
projections. The Grothendieck group of \(V(A)\) alone is not the definition
for an arbitrary nonunital algebra.

A nonunital star homomorphism \(A\to B\) induces the map on forced
unitizations and then on these kernels. The target functor must respect
the original finite-corner maps and algebraic equivalence relation.

## Depends on

- [Nonunital C-star algebras](../../../cstar-algebra.md).
- [Unitization inclusion](../../../../not-yet-classified/unitization/unitization-inclusion.md).
- [Scalar character of unitization](../../../../not-yet-classified/unitization/unitization-character.md).
- [Matrix unitization map](../../../../not-yet-classified/unitization/matrix-unitization-map.md).

## Proof depends on

- [Tensor products and compact stabilization](cstar-tensor-products.md).
- [Projection comparison](../../../../not-yet-classified/unitization/exists-is-star-projection-is-conj-unitiz.md).

## Expansion

Build the finite-corner directed system and the actual \(V(A)\) quotient,
then block addition and its descent. Construct group completion and the
relative kernel. Prove padding, projection and completed-stabilization
comparisons as separate results. Functoriality and the unital comparison
follow only after the defining quotient maps are fixed.

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*.
