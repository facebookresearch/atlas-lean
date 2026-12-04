# Compact form embedding is equivalent to compact resolvent

On a nonzero complex Hilbert space H: For a densely defined closed sectorial form, the inclusion j:Q→H is compact if and only if its associated operator has compact resolvent.

## Proof sketch

At s=1-gamma let B represent t+s⟨,⟩, so Re B=I on Q, and set C=B^-1j*, S=(T+s)^-1=jC. The identity ||Cf||_Q²=Re⟨f,Sf⟩ holds. If S is compact, a bounded sequence with convergent S images has C-Cauchy images by this identity; hence C is compact. The existing two-space Hilbert Schauder theorem makes C* compact. Since C*=j(B*)^-1, j=C*B* is compact. Conversely j compact makes S compact. The resolvent identity makes compactness independent of the resolvent point.

## Depends on

- [Representation of a closed sectorial form](../sectorial-form-foundations/closed-sectorial-form-representation.md)

## Proof depends on

- [The form-space formula for an associated resolvent](../sectorial-form-foundations/associated-sectorial-form-resolvent.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../bounded-operators/hilbert-adjoint-operator.md)
- [Schauder's theorem](../../../../compact-and-fredholm/schauder-s-theorem-on-compact-adjoints/is-compact-operator-adjoint.md)
- [The first resolvent identity for a closed operator](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/first-closed-operator-resolvent-identity.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VI Theorem3.3, printed pp.337–338; explicit energy/Schauder deduction from the checked representation identities.
