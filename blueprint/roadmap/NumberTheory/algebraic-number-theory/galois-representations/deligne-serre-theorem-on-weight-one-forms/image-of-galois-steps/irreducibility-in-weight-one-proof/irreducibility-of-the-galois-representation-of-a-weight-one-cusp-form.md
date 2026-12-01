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

The proof follows §8.7 of Deligne–Serre (pp. 526–527). Suppose that some line is stable. By
[the reducible case](reducible-two-dimensional-representation-with-finite-image.md) there are characters $\chi_1$, $\chi_2$ of $G$
with $\operatorname{Tr} \rho(\sigma) = \chi_1(\sigma) + \chi_2(\sigma)$ for every $\sigma \in G$; they are trivial on the kernel of $\rho$, so
they have finite order, their values are roots of unity, and they are unramified outside $N$. By
[the correspondence with Dirichlet characters](galois-characters-unramified-outside-n.md), applied to $\chi = \chi_1 \chi_2^{-1}$, there is a
Dirichlet character $\psi$ mod $M$, the prime factors of $M$ dividing $N$, with $\chi(F_p) = \psi(p)$ at the Frobenius elements of the
primes $p \nmid N$. As $|\chi_1| = |\chi_2| = 1$,

$$|a_p|^2 = |\chi_1(F_p) + \chi_2(F_p)|^2 = 2 + 2 \operatorname{Re} \psi(p) \qquad (p \nmid N).$$

If $\psi \ne 1$, the sum $\sum_p \psi(p) p^{-s}$ is $O(1)$ by the [estimates for prime sums](prime-sums-of-dirichlet-characters-near-one.md);
if $\psi = 1$, then $\psi(p) = 1$ for every $p \nmid N$, and $\sum_{p \nmid N} \operatorname{Re} \psi(p) p^{-s} \ge 0$. In both cases, as
$\sum_p p^{-s} = \log\bigl(1/(s-1)\bigr) + O(1)$ and the finitely many primes dividing $N$ change each sum by $O(1)$,

$$\sum_{p \nmid N} |a_p|^2 p^{-s} \ge 2 \log\bigl(1/(s-1)\bigr) - O(1) \qquad (s \to 1,\ s > 1),$$

which contradicts (5.1.1) of [Rankin's bound](../../analytic-input-steps/proof-of-rankin-bound/rankin-bound-for-the-mean-square-of-hecke-eigenvalues.md) for $k = 1$. Deligne and
Serre instead show that $\chi_1 \overline{\chi}_2$ is nontrivial, from $\chi_1 \chi_2 = \varepsilon$ and $\varepsilon(-1) = -1$; the two cases above make
that step unnecessary.

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../../modular-forms-of-type-k-epsilon.md), for cusp forms of type $(1, \varepsilon)$ and the operators $T_p$
- [Semisimple Galois representations with the same Frobenius polynomials are isomorphic](../equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md), for the conventions on unramified representations and Frobenius elements

## Proof depends on

- [A reducible two-dimensional representation with finite image is a sum of two characters](reducible-two-dimensional-representation-with-finite-image.md), for $\chi_1$ and $\chi_2$
- [Characters of Gal(Q̄/Q) of finite order unramified outside N come from Dirichlet characters](galois-characters-unramified-outside-n.md), for $\psi$
- [Prime sums of Dirichlet characters near s = 1](prime-sums-of-dirichlet-characters-near-one.md), for $\sum p^{-s} = \log(1/(s-1)) + O(1)$ and $\sum \psi(p) p^{-s} = O(1)$ when $\psi \ne 1$
- [Rankin's bound for the mean square of Hecke eigenvalues](../../analytic-input-steps/proof-of-rankin-bound/rankin-bound-for-the-mean-square-of-hecke-eigenvalues.md), for the contradiction

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.7, pp. 526–527 ("Il reste à montrer que ρ est
  irréductible. Si elle ne l'était pas, elle serait somme de deux représentations de degré 1"); Remarques 4.4 and 4.5,
  p. 514; Remarque 3.4, p. 513.
- J.-P. Serre, *Cours d'arithmétique*, Presses Universitaires de France, Paris (1970), VI.4.2, as cited in Deligne–Serre
  (1974), p. 526; not read.
