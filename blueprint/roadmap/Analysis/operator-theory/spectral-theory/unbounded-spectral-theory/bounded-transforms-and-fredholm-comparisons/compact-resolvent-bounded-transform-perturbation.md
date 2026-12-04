# Compact-resolvent bounded transforms differ compactly under bounded perturbation

Let D be densely defined self-adjoint with compact resolvent on a complex Hilbert space, and let V be a bounded self-adjoint operator. Put E=D+V on exactly Dom(D). Then E also has compact resolvent and, for $f(x)=x/\sqrt{1+x^2}$, the operator $f(E)-f(D)$ is compact.

## Proof sketch

The second resolvent identity writes R_E(i) as R_D(i) minus a bounded-compact product, so it is compact. Each h_L is a vanishing-at-infinity continuous function, hence h_L(E) and h_L(D) are compact by the compact-resolvent C-zero calculus. Their differences converge in norm by the explicit tail estimate, and compact endomorphisms form a norm-closed ideal.

## Depends on

- [The bounded transform is Lipschitz under a bounded self-adjoint perturbation](bounded-transform-perturbation-norm-estimate.md)
- [Compactness of a vanishing-at-infinity spectral function](../compact-resolvents/compact-resolvent-c0-calculus.md)
- [Compact operators as a closed star ideal](../../../../not-yet-classified/calkin/compact-endomorphism-closed-star-ideal.md)

## Proof depends on

- [The second resolvent identity for an operator sum](../self-adjoint-perturbation/self-adjoint-second-resolvent-identity.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Lemma6.5/(6.4), p.135; compact-operator norm-closure convention preceding Theorem6.6, p.136; Theorem3.1, pp.90–91.
