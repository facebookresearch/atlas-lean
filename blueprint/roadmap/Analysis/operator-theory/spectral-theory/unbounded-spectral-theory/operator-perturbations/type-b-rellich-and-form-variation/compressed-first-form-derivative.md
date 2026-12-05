# The first form derivative defines a self-adjoint operator on an isolated eigenspace

For a type(a)/type(B) pair Hermitian on the real axis, let t0 be real and lambda0 an isolated eigenvalue of A(t0) with finite multiplicity m≥1. Let M0=ker(A(t0)−lambda0), with its H-inner product. The compressed first form derivative is the unique bounded self-adjoint operator D_q on M0 such that ⟨u,D_q v⟩=q_prime(t0)[u,v] for all u,v∈M0. The derivative form is restricted to M0; no bounded extension of q_prime(t0) to all H is asserted.

## Construction

M0 is the closed range of the orthogonal Riesz projection and lies in Q0. Fix an H-orthonormal basis e_i of M0. The finite sum and Cauchy–Schwarz give ||u||_Q0≤(sum_i||e_i||_Q0²)^(1/2)||u||_H; boundedness of q_prime on Q0 therefore bounds its restriction in the H norm. Real difference quotients of Hermitian forms are Hermitian, and their Q0-norm limit q_prime is Hermitian. Riesz representation on M0, with the conjugate-first convention, gives the unique linear bounded D_q. The form symmetry is exactly ⟨u,D_q v⟩=⟨D_q u,v⟩, hence self-adjointness.

## Depends on

- [Associated operator families of type(B)](../form-holomorphic-families/holomorphic-operator-family-type-b.md)
- [Bounded linear operators between normed spaces](../../../../bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)
- [The Riesz spectral projection on a resolvent circle](../riesz-projections-and-eigenvalue-variation/riesz-spectral-projection.md)

## Proof depends on

- [A type(a) family is norm-holomorphic on a fixed form space](../form-holomorphic-families/type-a-fixed-form-space-holomorphy.md)
- [A real-centered Riesz circle of a self-adjoint operator gives an orthogonal projection](../unitary-transport-and-rellich-crossings/self-adjoint-riesz-projection-orthogonal.md)
- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../../../../hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)
- [Riesz representation theorem for Hilbert spaces](../../../../../hilbert-spaces/riesz-representation-hilbert.md)
- [Self-adjoint representation of a closed semibounded form](../../self-adjoint-perturbation/semibounded-form-representation.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [checked source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VII (4.49) and the associated finite-dimensional form operator immediately after it, printed pp.406–407.
