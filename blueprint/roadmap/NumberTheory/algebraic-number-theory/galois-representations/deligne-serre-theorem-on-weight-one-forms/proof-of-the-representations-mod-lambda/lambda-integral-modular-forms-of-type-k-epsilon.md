# λ-integral modular forms of type $(k, \varepsilon)$ form a free module stable under the Hecke operators

Let $K \subset \mathbb{C}$ be a number field, $\lambda$ a finite place of $K$, $\mathcal{O}_\lambda$ its valuation ring,
$\mathfrak{m}_\lambda$ the maximal ideal of $\mathcal{O}_\lambda$ and $k_\lambda = \mathcal{O}_\lambda/\mathfrak{m}_\lambda$. Let
$N \ge 1$, let $\varepsilon$ be a Dirichlet character mod $N$ with values in $K$ and $k \ge 1$ an integer with
$\varepsilon(-1) = (-1)^k$, and let $M$ be the set of
[modular forms of type $(k, \varepsilon)$ on $\Gamma_0(N)$](../modular-forms-of-type-k-epsilon.md) all of whose $q$-expansion
coefficients lie in $\mathcal{O}_\lambda$. Then:

1. $M$ is a free $\mathcal{O}_\lambda$-module of finite type;
2. for every prime $p \nmid N$ the Hecke operator $T_p$, given on $q$-expansions by
    $f|T_p = \sum_n a_{pn} q^n + \varepsilon(p) p^{k-1} \sum_n a_n q^{pn}$ for $f = \sum_n a_n q^n$, maps $M$ into itself,
    and these operators commute with each other;
3. an element $f$ of $M$ lies in $\mathfrak{m}_\lambda M$ if and only if $f \equiv 0 \pmod{\lambda}$, that is, all its
    coefficients lie in $\mathfrak{m}_\lambda$.

So the $T_p$, $p \nmid N$, induce pairwise commuting endomorphisms of $M/\mathfrak{m}_\lambda M$, and a form $f \in M$
with $f \not\equiv 0 \pmod{\lambda}$ that is an eigenvector of $T_p$ modulo $\lambda$ with eigenvalue $a_p \in k_\lambda$
has a nonzero image in $M/\mathfrak{m}_\lambda M$, an eigenvector of $T_p$ with eigenvalue $a_p$.

Deligne and Serre apply their lemma on lifting eigenvalues to the $T_p$ acting on this module (§6.10), which asks for a
free module of finite type. For 1: the complex vector space of modular forms of weight $k$ on $\Gamma_1(N)$ is
finite-dimensional, and a form is determined by its $q$-expansion, so finitely many coefficients $a_{m_1}, \dots,
a_{m_d}$ already determine a form of type $(k, \varepsilon)$; they embed $M$ in $\mathcal{O}_\lambda^d$, and a submodule
of a free module of finite type over the principal ideal domain $\mathcal{O}_\lambda$ is free of finite type. For 2: the
formula has coefficients in $\mathcal{O}_\lambda$ because $\varepsilon(p)$ is a root of unity in $K$, and $f|T_p$ is again
of type $(k, \varepsilon)$ (Deligne–Serre §1.6); that $T_p T_{p'} = T_{p'} T_p$ for primes $p \ne p'$ not dividing $N$
can be read off the formula, the coefficient of $q^m$ in both being
$a_{pp'm} + \varepsilon(p)p^{k-1} a_{p'm/p} + \varepsilon(p')p'^{k-1} a_{pm/p'} + \varepsilon(pp')(pp')^{k-1} a_{m/pp'}$. For 3:
if every coefficient of $f$ lies in $\mathfrak{m}_\lambda = \pi \mathcal{O}_\lambda$, then $f/\pi$ lies in $M$. For cusp
forms on $\Gamma_1(N)$ with rational integral coefficients the analogous lattice is that of
[the integral lattice of cusp forms](../analytic-input-steps/proof-of-the-integral-lattice-of-cusp-forms/integral-lattice-of-cusp-forms-and-algebraicity-of-hecke-eigenvalues.md).

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../modular-forms-of-type-k-epsilon.md), for forms of type $(k, \varepsilon)$ and the operators $T_p$
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md), for the free $\mathcal{O}_\lambda$-module $M$ of finite type
- [Eigenvector of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md), for the eigenvectors of the $T_p$ on $M/\mathfrak{m}_\lambda M$, which are nonzero

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the finite dimensionality of the space of modular forms of weight $k$ on $\Gamma_1(N)$, which Zagier derives, for a
  discrete subgroup of $\mathrm{SL}_2(\mathbb{R})$ with quotient of finite volume, from the count of zeros of a modular
  form;
- that a modular form is determined by its $q$-expansion, so that finitely many coefficient functionals determine an
  element of a finite-dimensional space of forms (a Sturm bound for forms of type $(k, \varepsilon)$ on $\Gamma_0(N)$
  gives them explicitly);
- that $T_p$ maps forms of type $(k, \varepsilon)$ on $\Gamma_0(N)$ to forms of the same type (Deligne–Serre §1.6), as a
  linear map on that space, and the computation of $T_p T_{p'}$ on $q$-expansions.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §6.10, p. 522 ("appliqué aux $T_p$ agissant sur le
  $\mathfrak{O}_\lambda$-module M des formes modulaires de type (k, ε) sur Γ₀(N), à coefficients dans
  $\mathfrak{O}_\lambda$"), with Lemme 6.11, p. 522, for the hypothesis that the module be free of finite type; §1.6 and
  (1.6.1), p. 509 ("On obtient ainsi une autre forme modulaire de type (k, ε) sur Γ₀(N)"); §2.3, p. 511 ("Les $T_p$
  commutent entre eux"); Proposition 2.7 and its proof, p. 512, for the analogous lattice $L$ of cusp forms with
  coefficients in $\mathbf{Z}$.
- D. Zagier, *Elliptic modular forms and their applications*, in *The 1-2-3 of Modular Forms*, Universitext,
  Springer (2008), 1–103,
  <https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-74119-0_1/fulltext.pdf>: §1.3, Proposition 3,
  p. 12 ("Let Γ be a discrete subgroup of SL(2, R) for which Γ\H has finite volume V. Then
  $\dim M_k(\Gamma) \le \frac{kV}{4\pi} + 1$ for all k ∈ Z"), with the subgroups of finite index of $\mathrm{SL}_2(\mathbb{Z})$ as examples, pp. 11–12; not read for this page.