# Arveson extension theorem

Let $S$ be an operator system in a unital complex C*-algebra $A$, and let $\phi:S\to
B(H)$ be completely positive. It has a completely positive extension
$\widetilde\phi:A\to B(H)$ with the same norm. When $\phi$ is unital the extension is
unital, since it agrees at the common identity.

## Proof sketch

The CP unit-norm formula first extends a map on a nonclosed system continuously to its
closure, preserving matrix cones by epsilon-unit approximation. For every
finite-dimensional subspace F⊂H, extend the compressed map into B(F) by the finite
matrix-functional argument, then regard the extension as zero on F-perp. The extensions
have a common norm bound and form a pointwise-WOT relatively compact family. Choose a
cofinal cluster limit; its matrix values remain positive because positive operator cones
are WOT closed. On the original system the finite compressions converge strongly to phi,
so the limit extends phi. It agrees at the unit and has the same norm by the unit-norm
formula. H=0 is the zero extension.

## Depends on

- [Concrete operator system](../../../../completely-positive-maps/concrete-operator-system.md)
- [Completely positive map between operator systems](../../../../completely-positive-maps/completely-positive-map.md)
- [C*-algebra, not necessarily with an identity element](../../../../cstar-algebra-structure/cstar-foundations/cstar-algebra.md)

## Proof depends on

- [The norm of a CP map on an operator system](../matrix-order-and-positive-maps/cp-map-unit-norm.md)
- [Arveson extension into a finite matrix algebra](finite-matrix-arveson-extension.md)
- [Compactness of uniformly bounded operator-valued maps](../../../../../operator-theory/bounded-operators/norms-and-operator-topologies/point-weak-operator-compactness.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), II.6.9.11–II.6.9.12, printed pp. 136–137.
