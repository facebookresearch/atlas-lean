# λ-adic representations attached to eigenforms of weight at least two

Let $N \ge 1$, let $\varepsilon$ be a Dirichlet character mod $N$ and $k \ge 2$ an integer with
$\varepsilon(-1) = (-1)^k$, and let $f \ne 0$ be a
[modular form of type $(k, \varepsilon)$ on $\Gamma_0(N)$](../modular-forms-of-type-k-epsilon.md), not necessarily a cusp
form, that is an eigenvector of the Hecke operators $T_p$, $p \nmid N$, with eigenvalues $a_p$. Let $K$ be a finite
extension of $\mathbb{Q}$ containing the $a_p$ and the $\varepsilon(p)$, let $\lambda$ be a finite place of $K$ with
residue characteristic $\ell$, and let $K_\lambda$ be the completion of $K$ at $\lambda$. Then there is a continuous semisimple
representation

$$\rho_\lambda \colon G \to \mathrm{GL}_2(K_\lambda), \qquad G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}),$$

unramified outside $N\ell$, such that

$$\operatorname{Tr}(F_{\rho_\lambda,p}) = a_p \qquad \text{and} \qquad \det(F_{\rho_\lambda,p}) = \varepsilon(p)\, p^{k-1} \qquad \text{for every prime } p \nmid N\ell,$$

where unramified, $F_{\rho_\lambda,p}$ (the image of the arithmetic Frobenius) and continuity are as on
[Semisimple Galois representations with the same Frobenius polynomials](../image-of-galois-steps/equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md),
$K_\lambda$ carrying its $\lambda$-adic topology. By that lemma these conditions determine $\rho_\lambda$ up to isomorphism.

This is Théorème 6.1 of Deligne–Serre, which they use without proof: in the introduction they ask the reader to accept
it until a complete proof by Deligne is published. Their Remarque 6.2 says how it is obtained: for an Eisenstein series
from Hecke's results, taking for $\rho_\lambda$ the direct sum of two representations of degree $1$; for a cusp form it
is proved in a special case by Deligne [4], and the general case is treated by another method by Langlands [11].

Proof. By [the dichotomy for eigenforms](eigenforms-are-cuspidal-or-eisenstein.md), either some nonzero cusp form $g$ of
type $(k, \varepsilon)$ on $\Gamma_0(N)$, an eigenvector of the $T_p$, $p \nmid N$, has the eigenvalues $a_p$, or
$a_p = \psi(p) + \psi'(p)\, p^{k-1}$ for every $p \nmid N$, for Dirichlet characters $\psi$, $\psi'$ with
$\psi\psi' = \varepsilon$. In the first case the
[representation of the cuspidal eigenform $g$](lambda-adic-representations-of-cuspidal-eigenforms.md), which has the same
$a_p$ and the same character $\varepsilon$, satisfies the conditions. In the second case the values of $\psi$ and
$\psi'$ lie in $K$: for an automorphism $\sigma$ of $\overline{\mathbb{Q}}$ over $K$ and a class $a$ prime to $N$,
$\sigma\psi(a) + \sigma\psi'(a)\, p^{k-1} = \psi(a) + \psi'(a)\, p^{k-1}$ for every prime $p \equiv a \pmod N$, since
$a_p \in K$, and two such primes, which exist by
[Dirichlet's theorem](../../../../distribution-of-primes/primes-in-progressions/dirichlet-density-primes-arithmetic-prog.md),
give $\sigma\psi'(a) = \psi'(a)$ and then $\sigma\psi(a) = \psi(a)$, as $k \ge 2$. So
[the sum of two characters](representation-of-a-sum-of-two-characters.md) applies, with $E = K_\lambda$. For a prime
$p \nmid N\ell$, the inertia groups at $p$ fix the roots of unity of order prime to $p$, as
[the cyclotomic fields $\mathbb{Q}(\zeta_m)$, $p \nmid m$, are unramified at $p$](../../../cyclotomic-fields/ramification-and-inertia-in-cyclotomic-fields/is-unramified-in-of-not-dvd.md), so $\rho$ is
unramified at $p$; and an arithmetic Frobenius element at $p$
[acts on them as $\zeta \mapsto \zeta^p$](arithmetic-frobenius-on-roots-of-unity.md), so $\rho$ has trace $a_p$ and determinant
$\psi\psi'(p)\, p^{k-1} = \varepsilon(p)\, p^{k-1}$ there.

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../modular-forms-of-type-k-epsilon.md), for forms of type $(k, \varepsilon)$ and the operators $T_p$
- [Semisimple Galois representations with the same Frobenius polynomials are isomorphic](../image-of-galois-steps/equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md), for the conventions on unramified representations and Frobenius elements

## Proof depends on

- [Eigenforms are cuspidal or Eisenstein](eigenforms-are-cuspidal-or-eisenstein.md), for the two cases
- [λ-adic representations attached to cuspidal eigenforms of weight at least two](lambda-adic-representations-of-cuspidal-eigenforms.md), in the cuspidal case
- [The representation of a sum of two characters](representation-of-a-sum-of-two-characters.md), in the Eisenstein case
- [Cyclotomic fields are unramified at primes not dividing $m$](../../../cyclotomic-fields/ramification-and-inertia-in-cyclotomic-fields/is-unramified-in-of-not-dvd.md), for the unramifiedness at $p \nmid N\ell$ in the Eisenstein case
- [An arithmetic Frobenius element raises roots of unity of order prime to p to the p-th power](arithmetic-frobenius-on-roots-of-unity.md), for the trace and determinant at $p \nmid N\ell$ in the Eisenstein case
- [Dirichlet density of primes in an arithmetic progression](../../../../distribution-of-primes/primes-in-progressions/dirichlet-density-primes-arithmetic-prog.md), for two primes in each class prime to $N$, which put the values of the characters in $K$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): Théorème 6.1 and (6.1.1), p. 520 ("Soit f une forme
  modulaire de type (k, ε) sur Γ₀(N), non identiquement nulle. On suppose que k ≧ 2 et que f est fonction propre des
  $T_p$, $p \nmid N$, avec pour valeurs propres $a_p$"); Remarque 6.2, p. 521; the introduction, p. 507, on the use of
  results of Deligne without published proof; §3.1 and footnote (1), pp. 512–513.
- P. Deligne, *Formes modulaires et représentations l-adiques*, Séminaire Bourbaki, exp. 355 (1968/69), Lecture Notes in
  Math. 179, Springer (1971), 139–172; R. P. Langlands, *Modular forms and l-adic representations*, Lecture Notes in
  Math. 349, Springer (1973), 361–500; E. Hecke, *Mathematische Werke*, p. 690: each as cited in Deligne–Serre (1974),
  p. 521; not read.
