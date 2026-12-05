# Very special Gamma-spaces

Let $\mathrm{Fin}_*$ have objects $n_+=\{0,1,\ldots,n\}$, basepoint $0$, and
basepoint-preserving maps. A reduced Gamma-space is a covariant functor
$P:\mathrm{Fin}_*\to\mathrm{sSet}$ with $P(0_+)=*$. This is Schwede's
$\Gamma^{\mathrm{op}}$ variance.

For $1\le i\le n$, let $p_i:n_+\to1_+$ send $i$ to $1$ and all other elements
to $0$. The functor is special if $P(n_+)\xrightarrow{(P(p_i))}P(1_+)^n$ is a
weak equivalence for every $n$. The fold $\nabla:2_+\to1_+$ sends both non-basepoints
to $1$ and gives the component monoid law through
$\pi_0P(1_+)^2\xleftarrow{\cong}\pi_0P(2_+)\xrightarrow{\pi_0P(\nabla)}\pi_0P(1_+)$.
A special Gamma-space is very special if this monoid is a group. Weak equivalence
here means weak homotopy equivalence of geometric realizations.

## Depends on

- [Functors](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Simplicial sets](../../../simplicial-homotopy-theory/simplicial-set.md)
- [Geometric realization](../../../simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/geometric-realization.md)
- [Homotopy groups and path components](../higher-homotopy-groups/homotopy-group.md)
- [Groups](../../../../GroupTheory/group-basics/group.md)

## Sources

- Stefan Schwede, Stable homotopical algebra and Γ-spaces, Math. Proc. Cambridge Philos. Soc. 126 (1999), 329–356 — [checked edition](https://www.math.uni-bonn.de/people/schwede/Gamma.pdf), §1, pp330–332, variance and special/very-special definitions.

## Expansion

Construct the finite-pointed indexing category and the component monoid induced by its projection/fold maps. Verify unit, associativity and commutativity from the finite-pointed-set functor identities. These definition supports precede any associated-spectrum theorem; no spectrum conclusion is part of this definition.
