# Separability of m + nπ_q

A nonzero endomorphism $[m]+[n]\circ\pi_q$ on an elliptic curve over $\mathbb{F}_q$ is separable exactly when $m$ is prime to $q$. In particular $\pi_q-[1]$ is a nonzero separable isogeny.

Let $E$ be an elliptic curve over a finite field $\mathbb{F}_q$, let $\pi_q\colon E\to E$, $(x,y)\mapsto(x^q,y^q)$, be the $q$-power Frobenius endomorphism on affine points, fixing the point at infinity, and let $m,n\in\mathbb{Z}$. Here $m+n\pi_q$ denotes $[m]+[n]\circ\pi_q$, with addition in the endomorphism ring. If $m$ is prime to $q$, then $m+n\pi_q$ is a nonzero separable [isogeny](isogeny-of-elliptic-curves.md). If $m$ is not prime to $q$ and $m+n\pi_q\ne0$, then $m+n\pi_q$ is inseparable. The specialization $n=0$ for nonzero $m$ is already part of the [multiplication-by-$m$ theorem](degree-of-multiplication-by-m.md).

## Proof sketch

For homomorphisms of elliptic curves, differentiation at the identity is additive: the differential of the addition map at the pair of identities adds the two tangent vectors. Its dual gives the additive pullback formula for invariant differentials (Galbraith, Theorem 9.7.2), since each invariant differential is determined by its value at the identity. Thus $[m]^*\omega_E=m\,\omega_E$. Frobenius has zero differential, since its affine coordinate functions are $q$-th powers. Hence $([m]+[n]\circ\pi_q)^*\omega_E=m\,\omega_E$. A nonzero pullback rules out the zero map; for any nonzero isogeny it is equivalent to separability by the criterion on differentials of the function-field extension. The pullback is nonzero exactly when the characteristic does not divide $m$.

## Depends on

- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md)

## Proof depends on

- [The invariant differential](../weierstrass-curves/invariant-differential.md)

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Theorem 9.7.2 and Corollary 9.7.3 (using Lemma 8.5.35), which refers to Silverman, *The Arithmetic of Elliptic Curves*, Corollaries III.5.3 to III.5.5, for full details.
