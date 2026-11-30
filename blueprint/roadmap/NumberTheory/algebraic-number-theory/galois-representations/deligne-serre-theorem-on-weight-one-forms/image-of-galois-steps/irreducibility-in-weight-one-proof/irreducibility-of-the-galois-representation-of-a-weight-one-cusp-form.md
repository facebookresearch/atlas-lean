# Irreducibility of the Galois representation of a weight-one cusp form

Let $N \ge 1$, let $\varepsilon$ be a Dirichlet character mod $N$ with $\varepsilon(-1) = -1$, and let $f \ne 0$ be a cusp
form of [type $(1, \varepsilon)$ on $\Gamma_0(N)$](../../modular-forms-of-type-k-epsilon.md) that is an eigenvector of the
Hecke operators $T_p$, $p \nmid N$, with eigenvalues $a_p$. Let $\rho \colon G \to \mathrm{GL}_2(\mathbb{C})$,
$G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$, be a representation with finite image, unramified outside $N$, with
$\operatorname{Tr}(F_{\rho,p}) = a_p$ and $\det(F_{\rho,p}) = \varepsilon(p)$ for every prime $p \nmid N$ (unramified and
$F_{\rho,p}$ as on
[Semisimple Galois representations with the same Frobenius polynomials](../equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md)).
Then $\rho$ is irreducible: no line of $\mathbb{C}^2$ is stable under every $\rho(\sigma)$.

This is §8.7 of Deligne–Serre, the last step of their proof of Théorème 4.1, applied to the representation of
[the cuspidal case](../weight-one-cuspidal-representation-proof/galois-representation-of-a-weight-one-cuspidal-eigenform.md).

Their proof (pp. 526–527). If $\rho$ were reducible it would be, by Maschke's theorem applied to its finite image, the
sum of two representations of degree $1$, characters of $G$ of finite order unramified outside $N$; these come from
[Dirichlet characters](galois-characters-unramified-outside-n.md) $\chi_1$, $\chi_2$, with
$F_{\chi_i,p} = \chi_i(\mathrm{Frob}_p) = \chi_i(p)$ for $p \nmid N$ (the character of $G$ in the middle, the Dirichlet character on the right), so that $a_p = \chi_1(p) + \chi_2(p)$ and
$\chi_1(p)\chi_2(p) = \varepsilon(p)$ for $p \nmid N$; as every class prime to the modulus contains primes,
$\chi_1 \chi_2 = \varepsilon$. Then

$$\sum |a_p|^2 p^{-s} = 2 \sum p^{-s} + \sum \chi_1(p) \overline{\chi}_2(p) p^{-s} + \sum \chi_2(p) \overline{\chi}_1(p) p^{-s}.$$

As $s \to 1$, $\sum p^{-s} = \log(1/(s-1)) + O(1)$. The character $\chi_1 \overline{\chi}_2$ is not trivial, since otherwise
$\varepsilon = \chi_1^2$ and $\varepsilon(-1) = 1$; so the two last sums are $O(1)$ by the
[estimates for prime sums](prime-sums-of-dirichlet-characters-near-one.md), and

$$\sum |a_p|^2 p^{-s} = 2 \log\bigl(1/(s-1)\bigr) + O(1) \qquad (s \to 1),$$

which contradicts (5.1.1) of [Rankin's bound](../../rankin-bound-for-the-mean-square-of-hecke-eigenvalues.md) for $k = 1$.

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../../modular-forms-of-type-k-epsilon.md), for cusp forms of type $(1, \varepsilon)$ and the operators $T_p$
- [Semisimple Galois representations with the same Frobenius polynomials are isomorphic](../equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md), for the conventions on unramified representations and Frobenius elements

## Proof depends on

- [Maschke's theorem](../../../../../../RepresentationTheory/finite-group-representations/maschke-decomposition.md), applied to the finite image of $\rho$, for the decomposition of a reducible $\rho$ into two characters
- [Characters of Gal(Q̄/Q) of finite order unramified outside N come from Dirichlet characters](galois-characters-unramified-outside-n.md), for $\chi_1$ and $\chi_2$
- [Dirichlet density of primes in an arithmetic progression](../../../../../distribution-of-primes/primes-in-progressions/dirichlet-density-primes-arithmetic-prog.md), for $\chi_1 \chi_2 = \varepsilon$ from the equality at the primes
- [Prime sums of Dirichlet characters near s = 1](prime-sums-of-dirichlet-characters-near-one.md), for $\sum p^{-s} = \log(1/(s-1)) + O(1)$ and $\sum \chi_1(p) \overline{\chi}_2(p) p^{-s} = O(1)$
- [Rankin's bound for the mean square of Hecke eigenvalues](../../rankin-bound-for-the-mean-square-of-hecke-eigenvalues.md), for the contradiction
- [Cyclotomic character and Tate twists](../../../cyclotomic-character-and-tate-twists.md), for the action of $G$ on the roots of unity through which a Dirichlet character is a character of $G$: complex conjugation $c$ acts on them by inversion, so $\varepsilon(c) = \varepsilon(-1)$ (Remarques 4.4 and 4.5)

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.7, pp. 526–527 ("Il reste à montrer que ρ est
  irréductible. Si elle ne l'était pas, elle serait somme de deux représentations de degré 1"); Remarques 4.4 and 4.5,
  p. 514; Remarque 3.4, p. 513.
- J.-P. Serre, *Cours d'arithmétique*, Presses Universitaires de France, Paris (1970), VI.4.2, as cited in Deligne–Serre
  (1974), p. 526; not read.
