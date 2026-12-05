# Weak form Feynman–Hellmann variation holds through crossings

Let q_z and A(z) be a type(a)/type(B) pair on a nonzero complex Hilbert space H, Hermitian on the real parameters near a real t0 in the parameter domain. Let lambda and phi be a local holomorphic eigenpair with phi norm-holomorphic into the fixed form space Q0, phi(z)∈D(A(z)), and ||phi(t0)||_H=1. Put lambda0=lambda(t0), which is real. For every u∈ker(A(t0)−lambda0), q_prime(t0)[u,phi(t0)]=lambda_prime(t0)⟨u,phi(t0)⟩. In particular lambda_prime(t0)=q_prime(t0)[phi(t0),phi(t0)]. The eigenvalue may have any multiplicity; the assertion assumes the actual form-holomorphic eigenpair and does not require phi_prime(t0) to lie in an operator domain.

## Proof sketch

For fixed u in the reference eigenspace, differentiate q_z[u,phi(z)]=lambda(z)⟨u,phi(z)⟩ on Q0. At t0, Hermitian symmetry and the representation identity for the first variable u∈D(A(t0)) give q_t0[u,phi_prime]=⟨A(t0)u,phi_prime⟩=lambda0⟨u,phi_prime⟩; these terms cancel. Taking u=phi(t0) and using normalization gives the diagonal formula. The inner product and form are conjugate-linear in the first variable, so lambda0 is conjugated when pulled from that variable; it is real here. No spectral-isolation hypothesis is used in this conditional identity.

## Depends on

- [Associated operator families of type(B)](../form-holomorphic-families/holomorphic-operator-family-type-b.md)
- [Closedness is completeness of the form space](../sectorial-form-foundations/closed-sectorial-form-hilbert-space.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)

## Proof depends on

- [A type(a) family is norm-holomorphic on a fixed form space](../form-holomorphic-families/type-a-fixed-form-space-holomorphy.md)
- [Representation of a closed sectorial form](../sectorial-form-foundations/closed-sectorial-form-representation.md)
- [Self-adjoint representation of a closed semibounded form](../../self-adjoint-perturbation/semibounded-form-representation.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [checked source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VII (4.49)–(4.50) and Problem4.19, printed pp.406–407; (4.56), printed p.408.
