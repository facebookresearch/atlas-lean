# Fourier realization of the negative Laplacian

On complex $L^2(\mathbb R^n)$, $n\ge1$, take $H_0u=-\sum_{j=1}^n\partial_j^2u$ with domain $H^2(\mathbb R^n)$: the derivatives through order two are weak derivatives in $L^2$. Under the unitary Fourier transform with phase $e^{-ix\cdot\xi}$, $H_0$ becomes multiplication by $|\xi|^2$ on its maximal domain. In particular, the transformed domain and action are

$$
\mathcal F D(H_0)=\{v\in L^2(\mathbb R^n):|\xi|^2v(\xi)\in L^2(\mathbb R^n)\},\qquad
\widehat{H_0u}(\xi)=|\xi|^2\widehat u(\xi)\quad(u\in D(H_0)).
$$

## Depends on

- [Fourier multiplier on its maximal $L^2$ domain](fourier-multiplier-on-its-maximal-domain.md)
- [Completeness of Sobolev spaces on open domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Weak derivative of order `m` on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Weak Laplacian on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-laplacian-on.md)
- [Unitary Equiv](../../../operator-algebras/hilbert-c-star-modules/adjointable-operators-on-hilbert-c-modules/unitary/unitary-equiv.md)

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Fourier transform on the Schwartz space](../../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Expansion

Attach the Fourier differentiation identity for weak derivatives, Teschl §7.2, (7.21)–(7.23), p. 195.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §7.3, (7.28)–(7.32), pp. 197–198; §7.2, (7.19), p. 194, and (7.21)–(7.23) with the discussion following them, p. 195.
