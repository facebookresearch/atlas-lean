# Decomposition into separable self-adjoint reducing spaces

Every densely defined self-adjoint A on an arbitrary complex Hilbert space admits an
orthogonal decomposition H=direct-sum_(i∈I) H_i into separable closed reducing
subspaces, with self-adjoint restrictions A_i. The index set can be empty when H=0, and
the operator sum has domain {x=(x_i):x_i∈D(A_i), sum_i||A_i x_i||^2<infinity}.

## Proof sketch

Use Zorn to choose a maximal orthogonal family of nonzero cyclic reducing spaces of R
and R*. The orthogonal complement of their closed sum still reduces the resolvents; a
nonzero vector there would add its nonzero cyclic space, so the complement is zero.
Coordinate restrictions of R give a bounded inverse to the exact-domain sum A_i+i,
identifying that sum with A.

## Depends on

- [Separable cyclic reducing subspaces of a resolvent](resolvent-cyclic-reducing-subspace.md)

## Proof depends on

- [Nonreal resolvents of a self-adjoint operator](self-adjoint-nonreal-resolvent.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.7.3.3 and I.7.4.2.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, American Mathematical Society, 2009; author online edition dated 12 February 2009 — [checked edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), §2.5, exact sum domain(2.95) and Theorem 2.23, printed pp.79–80.
