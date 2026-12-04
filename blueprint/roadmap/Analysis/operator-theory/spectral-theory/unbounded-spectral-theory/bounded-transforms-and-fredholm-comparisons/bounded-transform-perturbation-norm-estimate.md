# The bounded transform is Lipschitz under a bounded self-adjoint perturbation

Let D be densely defined self-adjoint and let V be a bounded self-adjoint operator on the same complex Hilbert space. Put E=D+V on exactly Dom(D). For $f(x)=x/\sqrt{1+x^2}$,

$$\|f(E)-f(D)\|\le\|V\|.$$

For the preceding truncations,

$$\|(f(E)-f(D))-(h_L(E)-h_L(D))\|\le\|V\|\bigl(1-\tfrac2\pi\arctan L\bigr).$$

Thus a bounded self-adjoint perturbation family gives norm-continuous bounded transforms with this same Lipschitz estimate.

## Proof sketch

Kato–Rellich gives self-adjointness on the original domain, since V has relative bound0. At w=√(1+t²), each of the two second-resolvent differences has norm at most ||V||/w². Integrate the paired difference, using the preceding norm-Riemann formula, to obtain the estimate on every finite interval and the integrable tail. The differences of truncations are norm Cauchy; their strong limit identifies their norm limit with f(E)−f(D). The integral of (1+t²)^−1 gives both displayed constants. Apply the same argument to two members of the family.

## Depends on

- [Resolvent truncations of the self-adjoint bounded transform](bounded-transform-resolvent-truncations.md)
- [Kato–Rellich self-adjointness](../self-adjoint-perturbation/kato-rellich-self-adjointness.md)

## Proof depends on

- [Nonreal resolvents of a self-adjoint operator](../self-adjoint-nonreal-resolvent.md)
- [The second resolvent identity for an operator sum](../self-adjoint-perturbation/self-adjoint-second-resolvent-identity.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem6.4 and Lemma6.5/(6.4), full proofs, p.135; spectral calculus, Theorem3.1, pp.90–91. The norm/tail bounds are the paired-resolvent deduction.
