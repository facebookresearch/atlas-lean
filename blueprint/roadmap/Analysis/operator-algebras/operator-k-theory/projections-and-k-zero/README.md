# Projections and K0

The statements below develop projections and k0.

## Statements

- [Absorption of a countably generated Hilbert module](hilbert-module-absorption.md)
- [Continuity of operator K-theory](operator-k-continuity.md)
- [Finite-corner stable matrix algebras](finite-corner-matrix-algebra.md)
- [Functoriality of operator K0](operator-k0-functoriality.md)
- [Graded Hilbert-module absorption](graded-hilbert-module-absorption.md)
- [Grothendieck groups of stable projections](projection-grothendieck-group.md)
- [Homotopy invariance of operator K0](operator-k0-homotopy-invariance.md)
- [K-theory of stable multiplier algebras vanishes](stabilized-multiplier-k-theory-vanishes.md)
- [K0 of the circle algebra](operator-k0-circle.md)
- [K0 of the complex scalars](operator-k0-complex-scalars.md)
- [Operator K0 for nonunital C*-algebras](operator-k0-nonunital.md)
- [Stable idempotent and projection models agree](stable-idempotent-projection-comparison.md)
- [Stable projection monoids](stabilized-projection-monoid.md)
- [Unital projection description of K0](operator-k0-unital-comparison.md)

## Further constructions and comparisons

- [Comparison of graded maximal and spatial tensors](graded-max-to-min-comparison.md)
- [Dense range under positive operator domination](positive-module-range-domination.md)
- [Isometry of coefficient unitization in maximal tensors](maximal-tensor-unitization-comparison.md)
- [Maps of projection Grothendieck groups](projection-group-map.md)
- [Maps of stabilized projection monoids](stable-projection-monoid-map.md)
- [Stable algebraic equivalence of idempotents](stable-idempotent-equivalence.md)
- [The compact weighted map in Hilbert-module absorption](weighted-absorption-map.md)
- [Universal property of graded maximal tensor products](graded-maximal-tensor-universal-property.md)

### Stable idempotents and relative operator K0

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

- Bruce Blackadar, *K-Theory for Operator Algebras*.

Edition, passage and scope details are recorded in the
[source inventory](../../../../../sources/functional-analysis-operator-k-foundations.md#relative-k0-scope).

### Kasparov stabilization of a countably generated Hilbert module

Let $B$ be a possibly nonunital complex C-star algebra and let $E$ be a
complete, countably generated right Hilbert $B$-module. Countable
generation means that a sequence $(\eta_n)$ has dense $B$-linear span.

The standard module $H_B$ is the norm completion of finite-support
$B$-valued sequences, with

$$
 \langle(b_n),(c_n)\rangle=\sum_n b_n^*c_n,\qquad
 \|(b_n)\|=\left\|\sum_n b_n^*b_n\right\|^{1/2}.
$$

There is an adjointable unitary

$$
 E\oplus H_B \ \cong\ H_B.
$$

A unitary here is a bijective $B$-linear map preserving the coefficient
inner product, with its inverse equal to its adjoint. The assertion uses
the completed modules and their given norms.

It holds for arbitrary $B$; sigma-unitality of $B$ is not a
hypothesis. When $B$ is not sigma-unital, $H_B$ itself need not be a
countably generated $B$-module. The zero module and zero coefficient
algebra are included.

For explicitly graded $B$ and $E$, use
$\widehat H_B=H_B\oplus H_B^{\mathrm{op}}$, with even and odd copies.
The graded form gives a degree-zero adjointable unitary
$E\oplus\widehat H_B\cong\widehat H_B$. In particular, it realizes $E$
as the range of a degree-zero adjointable projection in the graded standard
module.

- Bruce Blackadar, *K-Theory for Operator Algebras*.

Edition, passage and scope details are recorded in the
[source inventory](../../../../../sources/functional-analysis-operator-k-foundations.md#stabilization-scope).
