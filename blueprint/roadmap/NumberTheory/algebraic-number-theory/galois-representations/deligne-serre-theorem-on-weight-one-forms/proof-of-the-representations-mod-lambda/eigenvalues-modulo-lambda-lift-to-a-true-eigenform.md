# Eigenvalues modulo λ are reductions of the eigenvalues of a true eigenform

Let $K \subset \mathbb{C}$ be a number field, $\lambda$ a finite place of $K$ with valuation ring $\mathcal{O}_\lambda$,
maximal ideal $\mathfrak{m}_\lambda$ and residue field $k_\lambda$ of characteristic $\ell$, let $N \ge 1$, let
$\varepsilon$ be a Dirichlet character mod $N$ with values in $K$ and $k \ge 1$ an integer with
$\varepsilon(-1) = (-1)^k$. Let $f$ be a
[modular form of type $(k, \varepsilon)$ on $\Gamma_0(N)$](../modular-forms-of-type-k-epsilon.md) with coefficients in $K$ that is
$\lambda$-integral, with $f \not\equiv 0 \pmod{\lambda}$, and an eigenvector of $T_p$ modulo $\lambda$ with eigenvalue
$a_p \in k_\lambda$ for every prime $p \nmid N\ell$. Then there are a finite extension $K' \subset \mathbb{C}$ of $K$, a
finite place $\lambda'$ of $K'$ above $\lambda$, and a modular form $f'$ of type $(k, \varepsilon)$ on $\Gamma_0(N)$ with
coefficients in $K'$ such that

- $f'$ is $\lambda'$-integral and $f' \not\equiv 0 \pmod{\lambda'}$;
- $f'$ is an eigenvector of $T_p$ for every prime $p \nmid N$, with an eigenvalue $a'_p$ in the valuation ring
    $\mathcal{O}_{\lambda'}$ of $\lambda'$;
- $a'_p \equiv a_p \pmod{\lambda'}$ for every prime $p \nmid N\ell$, the residue field $k_\lambda$ being contained in that of
    $\lambda'$.

This is the reduction 6.10 of Deligne–Serre, completed in 6.12 by an eigenvector of $T_\ell$ when $\ell \nmid N$. By
[λ-integral modular forms of type $(k, \varepsilon)$](lambda-integral-modular-forms-of-type-k-epsilon.md), the forms of
type $(k, \varepsilon)$ with coefficients in $\mathcal{O}_\lambda$ form a free $\mathcal{O}_\lambda$-module $M$ of finite
type on which the $T_p$, $p \nmid N$, act as commuting endomorphisms, and the image of $f$ in $M/\mathfrak{m}_\lambda M$ is
a nonzero common eigenvector of the $T_p$, $p \nmid N\ell$, with eigenvalues $a_p$.
[Lifting common eigenvalues](../lifting-common-eigenvalues-over-a-discrete-valuation-ring.md) then gives a discrete
valuation ring $\mathcal{O}' \supseteq \mathcal{O}_\lambda$ with $\mathfrak{m}' \cap \mathcal{O}_\lambda = \mathfrak{m}_\lambda$
and fraction field $K'$ finite over $K$, and a nonzero common eigenvector $f'$ of these $T_p$ in
$\mathcal{O}' \otimes_{\mathcal{O}_\lambda} M$ with eigenvalues $a'_p \in \mathcal{O}'$ lifting the $a_p$. Embed $K'$ in
$\mathbb{C}$ over $K$; then $\mathcal{O}'$, a discrete valuation ring of the number field $K'$ containing $\mathbb{Z}$, is
the valuation ring of a finite place $\lambda'$ of $K'$, which lies above $\lambda$, and
$\mathcal{O}' \otimes_{\mathcal{O}_\lambda} M$ is a module of forms of type $(k, \varepsilon)$ with coefficients in
$\mathcal{O}_{\lambda'}$, in which $f'$ may be divided by a power of a uniformizer until $f' \not\equiv 0 \pmod{\lambda'}$.
When $\ell \nmid N$, the common eigenspace of the $T_p$, $p \nmid N\ell$, in $K' \otimes_{\mathcal{O}_\lambda} M$ is stable
under $T_\ell$, which commutes with them; after a further finite extension it contains an eigenvector of $T_\ell$,
normalized in the same way, whose eigenvalue lies in the valuation ring because $T_\ell$ preserves the lattice.

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../modular-forms-of-type-k-epsilon.md), for forms of type $(k, \varepsilon)$ and the operators $T_p$

## Proof depends on

- [λ-integral modular forms of type $(k, \varepsilon)$ form a free module stable under the Hecke operators](lambda-integral-modular-forms-of-type-k-epsilon.md), for the module $M$ and the commuting $T_p$
- [Lifting common eigenvalues from the residue field of a discrete valuation ring](../lifting-common-eigenvalues-over-a-discrete-valuation-ring.md), applied to the $T_p$, $p \nmid N\ell$, on $M$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §6.10, p. 522 ("Il suffit de vérifier qu'il existe f′
  comme en 6.8, avec (k′, ε′) = (k, ε), et vecteur propre des $T_p$. Cela résulte du lemme suivant, appliqué aux $T_p$
  agissant sur le $\mathfrak{O}_\lambda$-module M des formes modulaires de type (k, ε) sur Γ₀(N), à coefficients dans
  $\mathfrak{O}_\lambda$"); Lemme 6.11, p. 522; §6.12, p. 523 ("comme $T_l$ commute aux $T_p$, on peut aussi supposer
  que f est vecteur propre de $T_l$ si l ∤ N").