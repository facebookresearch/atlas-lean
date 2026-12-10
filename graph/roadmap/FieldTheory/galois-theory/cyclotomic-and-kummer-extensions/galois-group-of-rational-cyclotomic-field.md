# The Galois group of the $n$-th cyclotomic field over $\mathbb{Q}$ is $(\mathbb{Z}/n\mathbb{Z})^\times$

Let $n \ge 1$ be an integer and let $E$ be a
[splitting field](../../extensions-and-closure/splitting-field-existence.md) of $X^n - 1$ over $\mathbb{Q}$, so that
$E = \mathbb{Q}(\zeta)$ for every primitive $n$-th root of unity $\zeta \in E$. Then the injective homomorphism

$$\mathrm{Gal}(E/\mathbb{Q}) \to (\mathbb{Z}/n\mathbb{Z})^\times, \qquad \sigma \mapsto i \text{ where } \sigma(\xi) = \xi^i \text{ whenever } \xi^n = 1,$$

of [the embedding of the Galois group of $X^n - 1$](galois-group-of-x-pow-sub-one-embeds-in-units.md) is an
[isomorphism](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md) of groups.

## Depends on

- [The Galois group of $X^n - 1$ embeds in the unit group of $\mathbb{Z}/n\mathbb{Z}$](galois-group-of-x-pow-sub-one-embeds-in-units.md), for $E = \mathbb{Q}(\zeta)$ and the homomorphism
- [Every polynomial over a field has a splitting field](../../extensions-and-closure/splitting-field-existence.md)
- [Isomorphism of groups](../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [Irreducibility of the cyclotomic polynomials over the rationals](cyclotomic-irreducible-over-rationals.md), so that $\Phi_n$ is the minimal polynomial of $\zeta$ over $\mathbb{Q}$
- [The cyclotomic polynomial $\Phi_n$ is monic of degree $\varphi(n)$ with integer coefficients](cyclotomic-polynomial-monic-integer-coefficients.md), for $[\mathbb{Q}(\zeta) : \mathbb{Q}] = \varphi(n)$
- [Four equivalent characterizations of finite Galois extensions](../galois-extension-characterization.md), for $\lvert \mathrm{Gal}(E/\mathbb{Q}) \rvert = [E : \mathbb{Q}]$
- [Euler's totient function](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-totient.md), as $\varphi(n)$ is the order of $(\mathbb{Z}/n\mathbb{Z})^\times$

## Sources

- Keith Conrad, *Cyclotomic extensions*, expository notes, PDF of 12 November 2025,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>, Theorem 2.5, p. 4 (the embedding
  $\mathrm{Gal}(\mathbb{Q}(\mu_n)/\mathbb{Q}) \to (\mathbb{Z}/(n))^\times$ of Theorem 2.3 is an isomorphism).
- J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>,
  Chapter 5, section "Cyclotomic extensions", pp. 65–66: Lemma 5.9 (for a field $F$ of characteristic not dividing $n$,
  $\Phi_n$ is irreducible over $F$ if and only if $[F[\zeta] : F] = \varphi(n)$, if and only if
  $\mathrm{Gal}(F[\zeta]/F) \to (\mathbb{Z}/n\mathbb{Z})^\times$ is an isomorphism) with Theorem 5.10, and the
  sentence before them announcing surjectivity for all $n$ when $F = \mathbb{Q}$; this is the proof cited above.
