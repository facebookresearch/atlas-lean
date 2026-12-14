# Trace and determinant of Frobenius on the $n$-torsion

On the $n$-torsion of an elliptic curve over $\mathbb{F}_q$, with $n$ prime to $q$, the Frobenius endomorphism acts with trace the Frobenius trace and determinant $q$ modulo $n$, so its characteristic polynomial is $x^2 - tx + q$ modulo $n$.

Let $E$ be an elliptic curve over $\mathbb{F}_q$, let $n \ge 1$ be an integer with $\gcd(n, q) = 1$, and let $t = q + 1 - \#E(\mathbb{F}_q)$ be its [Frobenius trace](frobenius-trace.md). Let $E[n]$ be the group of points of $E$ over an algebraic closure $\overline{\mathbb{F}}_q$ killed by $n$; since $n$ is prime to the characteristic, $E[n] \cong \mathbb{Z}/n\mathbb{Z} \oplus \mathbb{Z}/n\mathbb{Z}$ is a free $\mathbb{Z}/n\mathbb{Z}$-module of rank $2$ (by the [structure of prime-power torsion](../isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md) and the Chinese remainder theorem). The $q$-power Frobenius endomorphism $\pi(x : y : z) = (x^q : y^q : z^q)$ of $E$ is a group homomorphism, so it maps $E[n]$ to itself; let $\pi_n$ be the $\mathbb{Z}/n\mathbb{Z}$-linear map it induces on $E[n]$.

**Theorem.**

$$
\operatorname{tr} \pi_n \equiv t \pmod n \qquad\text{and}\qquad \det \pi_n \equiv q \pmod n .
$$

Hence the characteristic polynomial of $\pi_n$ is $x^2 - t x + q$ with coefficients reduced modulo $n$.

## Depends on

- [Frobenius trace](frobenius-trace.md)
- [Structure of the prime-power torsion of an elliptic curve](../isogenies-of-elliptic-curves/structure-of-prime-power-torsion.md)

## Proof depends on

- [Existence and uniqueness of the dual isogeny](../isogenies-of-elliptic-curves/dual-isogeny.md)
- [Composition, sum and double-dual rules for dual isogenies](../isogenies-of-elliptic-curves/properties-of-the-dual-isogeny.md)
- [The kernel of a nonzero isogeny has order its separable degree](../isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)
- [In positive characteristic, every nonzero isogeny is a separable isogeny after a power of Frobenius](../isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md)

## Expansion

A good expansion adds a page for each pending prerequisite below.

- Proof prerequisite: the sum of an inseparable and a separable isogeny is separable, so that $\pi - 1$ is separable and $\#E(\mathbb{F}_q) = \#\ker(\pi - 1) = \deg(\pi - 1)$ (Sutherland, Lecture 7, Lemma 7.1 and the proof of Theorem 7.3).
- Proof prerequisite: the Weil pairing on $E[n]$, for the congruences at every $n$ prime to $q$ (Sutherland, Lecture 6, proof of Theorem 6.20, which proves them there only for odd $n \ge 2\sqrt{\deg\alpha} + 1$ prime to $\deg\alpha$ and defers the general case to the Weil pairing).

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 6 notes, MIT, Fall 2023, <https://math.mit.edu/classes/18.783/2023/LectureNotes6.pdf>, Theorem 6.1 and the discussion before Lemma 6.19 ($E[n] \cong \mathbb{Z}/n\mathbb{Z} \oplus \mathbb{Z}/n\mathbb{Z}$ for $n$ prime to the characteristic, and the matrix of the restriction of an endomorphism to $E[n]$), and Theorem 6.20 ($\operatorname{tr}\alpha \equiv \operatorname{tr}\alpha_n$ and $\deg\alpha \equiv \det\alpha_n \pmod n$ for every endomorphism $\alpha$), applied to $\alpha = \pi$.
- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 7 notes, MIT, Fall 2023, <https://math.mit.edu/classes/18.783/2023/LectureNotes7.pdf>, Theorem 7.3 and its proof ($\#E(\mathbb{F}_q) = q + 1 - t$ with $t = \operatorname{tr}\pi$, and $\deg \pi = q$).
