# The Galois group of the $n$-th cyclotomic field over $\mathbb{Q}$ is $(\mathbb{Z}/n\mathbb{Z})^\times$

Let $n \ge 1$ be an integer and let $E$ be a
splitting field of $X^n - 1$ over $\mathbb{Q}$, so that
$E = \mathbb{Q}(\zeta)$ for every primitive $n$-th root of unity $\zeta \in E$. Then the injective homomorphism

$$\mathrm{Gal}(E/\mathbb{Q}) \to (\mathbb{Z}/n\mathbb{Z})^\times, \qquad \sigma \mapsto i \text{ where } \sigma(\xi) = \xi^i \text{ whenever } \xi^n = 1,$$

is an isomorphism of groups.

## Remarks

The [cyclotomic Galois equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Cyclotomic/Gal.lean#L75 "IsCyclotomicExtension.autEquivPow") holds over a field for a positive index and a cyclotomic extension when its cyclotomic polynomial is irreducible over the base. Over the rationals that irreducibility is [the rational irreducibility theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Roots.lean#L190 "Polynomial.cyclotomic.irreducible_rat"). The equivalence acts by the [indicated power on each root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Cyclotomic/Gal.lean#L118 "IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one").

## Sources

- Keith Conrad, *Cyclotomic extensions*, expository notes, PDF of 12 November 2025,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>, Theorem 2.5, p. 4 (the embedding
  $\mathrm{Gal}(\mathbb{Q}(\mu_n)/\mathbb{Q}) \to (\mathbb{Z}/(n))^\times$ of Theorem 2.3 is an isomorphism).
- J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>,
  Chapter 5, section "Cyclotomic extensions", pp. 65–66: Lemma 5.9 (for a field $F$ of characteristic not dividing $n$,
  $\Phi_n$ is irreducible over $F$ if and only if $[F[\zeta] : F] = \varphi(n)$, if and only if
  $\mathrm{Gal}(F[\zeta]/F) \to (\mathbb{Z}/n\mathbb{Z})^\times$ is an isomorphism) with Theorem 5.10, and the
  sentence before them announcing surjectivity for all $n$ when $F = \mathbb{Q}$.
