# Dirichlet characters as characters of Gal(Q̄/Q)

Let $N \ge 1$, let $G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$, and let $\kappa_N \colon G \to (\mathbb{Z}/N\mathbb{Z})^*$ be the homomorphism
giving the action of $G$ on the $N$-th roots of unity: $\sigma(\zeta) = \zeta^{a}$ for every $\zeta \in \overline{\mathbb{Q}}$ with
$\zeta^N = 1$, where $a \in \mathbb{Z}$ represents $\kappa_N(\sigma)$; it is the reduction modulo $N$ of the
[cyclotomic character](../../../cyclotomic-character-and-tate-twists.md). For a Dirichlet character
$\chi \colon (\mathbb{Z}/N\mathbb{Z})^* \to \mathbb{C}^*$ mod $N$, the composite $\chi \circ \kappa_N \colon G \to \mathbb{C}^*$ is a
linear representation of degree $1$ with finite image, continuous for the discrete topology of $\mathbb{C}$, unramified
at every prime $p \nmid N$, and, writing $\chi$ also for this character of $G$,

$$F_{\chi,p} = \chi(\mathrm{Frob}_p) = \chi(p) \qquad \text{for every prime } p \nmid N,$$

with the character of $G$ in the middle and the Dirichlet character on the right, where $\mathrm{Frob}_p$ is the
Frobenius substitution at a place of $\overline{\mathbb{Q}}$ above $p$, in Artin's convention, as on
[Lemme 3.2](../equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md). In particular
$F_{\chi,p}$ does not depend on the choice of the place.

This is the identification of Remarque 4.4 of Deligne–Serre, which they use for the character $\varepsilon$ and, in
§8.1, for the characters $\chi_1$ and $\chi_2$ of an Eisenstein series.

Proof. The homomorphism $\kappa_N$ factors through the finite quotient $\operatorname{Gal}(\mathbb{Q}(\mu_N)/\mathbb{Q})$, so its kernel is
open. For $p \nmid N$ the field $\mathbb{Q}(\mu_N)$ is unramified at $p$, so the inertia groups of the places above $p$ act
trivially on the $N$-th roots of unity, and $\chi \circ \kappa_N$ is unramified at $p$. A Frobenius substitution $\sigma$ at a
place $w$ above $p$ satisfies $\sigma(x) \equiv x^p$ modulo the maximal ideal of the valuation ring of $w$ for every $x$ in that
ring, so $\zeta^{a} = \sigma(\zeta) \equiv \zeta^p$ for a primitive $N$-th root of unity $\zeta$. As $p \nmid N$, the residue map is
injective on the $N$-th roots of unity, so $\zeta^a = \zeta^p$ and $\kappa_N(\sigma) = p$.

## Depends on

- [Cyclotomic character and Tate twists](../../../cyclotomic-character-and-tate-twists.md), for the action of $G$ on the roots of unity
- [Frobenius conjugacy class](../../../../../../RingTheory/ramification/frobenius-elements/conjugacy-class-of-the-arithmetic-frobenius-at-a/arith-frob-conj-class.md), for the Frobenius substitutions

## Proof depends on

- [Cyclotomic fields are unramified at primes not dividing $m$](../../../../cyclotomic-fields/ramification-and-inertia-in-cyclotomic-fields/is-unramified-in-of-not-dvd.md), applied to $\mathbb{Q}(\mu_N)$
- [Roots of unity under the residue map of a valuation subring](../../../../../../RingTheory/valuation-rings/residue-fields-of-valuation-rings/residue-inj-on-pow-eq-one-and-exists-res.md), for the injectivity of the residue map on the $N$-th roots of unity

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): Remarque 4.4, p. 514 ("c'est simplement le composé
  de ε et de l'homomorphisme G → (Z/NZ)* fourni par l'action de G sur les racines N-ièmes de l'unité"); §8.1, p. 525
  ("où les $\chi_i$ sont identifiés à des représentations de degré 1 de G, cf. 4.4").
- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Introduction, p. 7 ($\operatorname{Gal}(\mathbb{Q}[\zeta_m]/\mathbb{Q}) \simeq (\mathbb{Z}/m\mathbb{Z})^\times$ with $[n]$ acting as $\zeta \mapsto \zeta^n$; a prime
  $p \nmid m$ is unramified in $\mathbb{Q}[\zeta_m]$ and its Frobenius element is $[p]$).
