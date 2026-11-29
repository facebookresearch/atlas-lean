# The representation of a sum of two characters

Let $N \ge 1$ and $k \ge 1$, let $\psi$ and $\psi'$ be Dirichlet characters mod $N$ with values in a number field $K$,
let $\lambda$ be a finite place of $K$ with residue characteristic $\ell$ and $K_\lambda$ the completion of $K$ at
$\lambda$, and let $G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$. Let $\tilde\psi \colon G \to K^\times$ be the
character that factors through $\operatorname{Gal}(\mathbb{Q}(\zeta_N)/\mathbb{Q}) \cong (\mathbb{Z}/N\mathbb{Z})^\times$, where
$\sigma$ corresponds to the class $a$ with $\sigma(\zeta_N) = \zeta_N^a$, followed by $\psi$; define $\tilde\psi'$ in the
same way, and let $\chi_\ell \colon G \to \mathbb{Z}_\ell^\times$ be the
[$\ell$-adic cyclotomic character](../../cyclotomic-character-and-tate-twists.md). Then

$$\rho = \tilde\psi \oplus \tilde\psi' \chi_\ell^{\,k-1} \colon G \to \mathrm{GL}_2(K_\lambda)$$

is a continuous semisimple representation, unramified outside $N\ell$, and for every prime $p \nmid N\ell$

$$\operatorname{Tr}(F_{\rho,p}) = \psi(p) + \psi'(p)\, p^{k-1} \qquad \text{and} \qquad
\det(F_{\rho,p}) = \psi(p)\psi'(p)\, p^{k-1},$$

with the conventions of [Semisimple Galois representations with the same Frobenius polynomials](../semisimple-galois-representations-with-equal-frobenius-polynomials.md).

Proof. Both characters are continuous: $\tilde\psi$ factors through a finite quotient, and $\chi_\ell$ is continuous for
the $\ell$-adic topology. A direct sum of characters is semisimple. The character $\tilde\psi$ is trivial on the inertia
groups at primes $p \nmid N$, which act trivially on $\mathbb{Q}(\zeta_N)$, and $\chi_\ell$ is trivial on those at
$p \ne \ell$; an arithmetic Frobenius element at $p \nmid N$ sends $\zeta_N$ to $\zeta_N^p$, so $\tilde\psi$ takes the value
$\psi(p)$ on it, and $\chi_\ell$ takes the value $p$ on it for $p \ne \ell$. The trace and determinant of the diagonal
matrix with entries $\psi(p)$ and $\psi'(p) p^{k-1}$ are as stated.

This is the representation that Deligne and Serre take for an Eisenstein series in their Remarque 6.2: the direct sum
of two representations of degree $1$.

## Depends on

- [Cyclotomic character and Tate twists](../../cyclotomic-character-and-tate-twists.md), for $\chi_\ell$
- [Frobenius conjugacy class](../../../../../RingTheory/ramification/frobenius-elements/conjugacy-class-of-the-arithmetic-frobenius-at-a/arith-frob-conj-class.md), for the arithmetic Frobenius elements
- [Semisimple Galois representations with the same Frobenius polynomials are isomorphic](../semisimple-galois-representations-with-equal-frobenius-polynomials.md), for the conventions on unramified representations and Frobenius elements

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): Remarque 6.2, p. 521, for the Eisenstein case.
