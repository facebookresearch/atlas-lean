# Units in subrings of a rational function field over an algebraic extension of a finite field

Let $p$ be prime, let $K$ be a field algebraic over $\mathbb F_p$, and let $x$ be an
indeterminate. Let $S$ be a unital subring of $K(x)$, not necessarily containing $K$.
Fix an algebraic closure $L$ of $K$ and consider the points of $L$ together with $\infty$.

For a nonzero rational function in reduced form $P(x)/Q(x)$, its order at $a\in L$ is
the multiplicity of $a$ in $P$ minus its multiplicity in $Q$. At $\infty$ the order is
$\deg Q-\deg P$. Positive order means a zero and negative order means a pole.

A nonzero $f\in S$ is a unit of $S$ if and only if at every zero of $f$ there is a
nonzero element of $S$ with a pole at that point. The element with a pole may depend
on the zero. The condition is vacuous for nonzero constants.

## Depends on

- [Algebraic extension of fields](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-extension.md)
- [Subring containing the identity](../../rings-and-fields/subring-with-identity.md)
- [Reduced numerator and denominator](../../../FieldTheory/transcendental-extensions/reconstruction-from-a-reduced-polynomial-fractio/recovering-a-rational-function.md)
- [Every field has an algebraic closure](../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [The multiset of polynomial roots](../../zeros-of-polynomials/polynomial-root-multiset.md), for the multiplicities over $L$.

## Proof depends on

- [Transitivity of algebraicity](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-over-algebraic-is-algebraic.md), for the constants in $L$.
- [A polynomial relation for the indeterminate over a rational subfield](../../../FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/polynomial-relation.md), in a coordinate with a pole at the chosen point.
- [Integral elements via finite modules](../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/integral-element-finite-module-criterion.md)
- [Transitivity of integrality](../../../RingTheory/integral-extensions/integrality-transitive.md)

## Expansion

Treat a pole at infinity separately from a finite pole $a$, where the coordinate is
$1/(x-a)$. Account for the coefficients of the monic relations and for descent of the
inverse to $S$ itself.

## Sources

The criterion is derived here. The conventions for subrings and algebraic extensions
are those in the statement prerequisites.
