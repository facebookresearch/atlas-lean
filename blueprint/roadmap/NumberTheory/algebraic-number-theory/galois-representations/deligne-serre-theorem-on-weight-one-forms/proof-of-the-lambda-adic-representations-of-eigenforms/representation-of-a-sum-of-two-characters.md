# The representation of a sum of two characters

Let $N \ge 1$ and $k \ge 1$, let $\psi$ and $\psi'$ be Dirichlet characters mod $N$ with values in a field $K$, let $E$
be a topological field with a ring homomorphism $\iota \colon K \to E$ and a continuous ring homomorphism $j \colon
\mathbb{Z}_\ell \to E$ for a prime $\ell$ — the case of interest is the completion $E = K_\lambda$ of a number field $K$
at a finite place $\lambda$ above $\ell$ — and let $G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$. Let
$\tilde\psi \colon G \to K^\times$ send $\sigma$ to $\psi(a)$, where $a \in (\mathbb{Z}/N\mathbb{Z})^\times$ is the
class with $\sigma(\zeta) = \zeta^a$ for every $N$-th root of unity $\zeta$, define $\tilde\psi'$ in the same way, and
let $\chi_\ell \colon G \to \mathbb{Z}_\ell^\times$ be the [$\ell$-adic cyclotomic
character](../../cyclotomic-character-and-tate-twists.md). Then the representation

$$\rho = \tilde\psi \oplus \tilde\psi' \chi_\ell^{\,k-1} \colon G \to \mathrm{GL}_2(E),$$

the diagonal matrix with entries $\iota(\tilde\psi(\sigma))$ and $\iota(\tilde\psi'(\sigma))\,
j(\chi_\ell(\sigma))^{k-1}$:

- is continuous for the Krull topology on $G$;
- is semisimple: its $E[G]$-module is semisimple;
- for every prime $p \nmid N$ with $p \ne \ell$, is trivial on every $\sigma \in G$ that fixes the roots of unity of
  order prime to $p$;
- for every such $p$ and every $\sigma \in G$ with $\sigma(\zeta) = \zeta^p$ for the roots of unity $\zeta$ of order
  prime to $p$, has trace $\iota(\psi(p)) + \iota(\psi'(p))\, p^{k-1}$ and determinant $\iota(\psi(p)\psi'(p))\,
  p^{k-1}$.

In particular $\rho$ is unramified outside $N\ell$, with $\operatorname{Tr}(F_{\rho,p}) = \psi(p) + \psi'(p)\, p^{k-1}$
and $\det(F_{\rho,p}) = \psi(p)\psi'(p)\, p^{k-1}$ for $p \nmid N\ell$, with the conventions of [Semisimple Galois
representations with the same Frobenius
polynomials](../semisimple-galois-representations-with-equal-frobenius-polynomials.md): the inertia groups at $p$ fix
the roots of unity of order prime to $p$, and an arithmetic Frobenius element at $p$ acts on them as $\zeta \mapsto
\zeta^p$.

Proof. The character $\tilde\psi$ is constant on the cosets of the open subgroup fixing the $N$-th roots of unity, and
$\chi_\ell$ is continuous, so $\rho$ is continuous. Its module is the sum of the two coordinate lines, each a simple
submodule. An element fixing the roots of unity of order prime to $p$ acts trivially on the $N$-th and the $\ell$-power
roots of unity, so $\tilde\psi$, $\tilde\psi'$ and $\chi_\ell$ are $1$ on it; an element acting on them as $\zeta
\mapsto \zeta^p$ has $\tilde\psi = \psi(p)$, $\tilde\psi' = \psi'(p)$ and $\chi_\ell = p$.

This is the representation that Deligne and Serre take for an Eisenstein series in their Remarque 6.2: the direct sum of
two representations of degree $1$.

## Depends on

- [Cyclotomic character and Tate twists](../../cyclotomic-character-and-tate-twists.md), for $\chi_\ell$
- [Frobenius conjugacy class](../../../../../RingTheory/ramification/frobenius-elements/conjugacy-class-of-the-arithmetic-frobenius-at-a/arith-frob-conj-class.md), for the arithmetic Frobenius elements
- [Semisimple Galois representations with the same Frobenius polynomials are isomorphic](../semisimple-galois-representations-with-equal-frobenius-polynomials.md), for the conventions on unramified representations and Frobenius elements

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): Remarque 6.2, p. 521, for the Eisenstein case.
