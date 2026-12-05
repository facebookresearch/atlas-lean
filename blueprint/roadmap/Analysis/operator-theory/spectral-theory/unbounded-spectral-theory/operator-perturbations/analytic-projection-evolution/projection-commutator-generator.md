# The derivative of a holomorphic projection is its commutator with the transport generator

Let H be a complex Hilbert space, O⊂C open, and P:O→L(H) operator-norm holomorphic with P(z)^2=P(z). Set K(z)=P_prime(z)P(z)-P(z)P_prime(z). Then P P_prime P=0 and P_prime=KP-PK. At any real t∈O for which P(s)*=P(s) on a real neighborhood of t, K(t)*=-K(t).

## Proof sketch

Differentiate P^2=P to get P_prime P+P P_prime=P_prime, and multiply on both sides by P to get P P_prime P=0. Expanding the commutator gives KP-PK=P_prime P+P P_prime=P_prime. On the real axis adjoint is continuous real-linear, so P_prime is self-adjoint and reversing the ordered products gives K*=-K.

## Depends on

- [Holomorphic bounded-operator families](../bounded-holomorphy-and-graph-models/bounded-holomorphic-operator-family.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../bounded-operators/hilbert-adjoint-operator.md)

## Sources

- Tosio Kato, *Perturbation Theory for Linear Operators*, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), II §4.2, (4.4)–(4.8), p. 100, including the infinite-dimensional footnote.
- Barry Simon, *Tosio Kato’s work on non-relativistic quantum mechanics, Part 2*, Bulletin of Mathematical Sciences 9 (2019), 1950005, [Theorem 17.3](https://par.nsf.gov/servlets/purl/10093266), pp. 1950005-57–58, (17.12)–(17.23), for unitary transport on a Hilbert space.
