# Potential good reduction from a commutative ℓ-adic Galois image

**Lemma (Milne, Corollary 6.13).** Let $K$ be a complete discretely valued field of characteristic zero with valuation ring $\mathcal O_K$, maximal ideal $\mathfrak m_K$, and finite residue field of characteristic $p$. Let $A$ be an abelian variety over $K$ and let $\ell$ be a prime different from $p$. Write $T_\ell A$ for the inverse limit of the groups $A[\ell^n](\overline K)$ of geometric $\ell^n$-torsion points under multiplication by $\ell$. If the image of $\operatorname{Gal}(\overline K/K)$ on $T_\ell A$ is commutative, then there is a finite extension $L/K$ over whose valuation ring $A_L$ extends to an abelian scheme.

**Proof.** Let $J$ be the image of inertia on $T_\ell A$. Because the representation has commutative image, local class field theory expresses $J$ as a continuous quotient of $\mathcal O_K^\times$. The image $P$ of $1+\mathfrak m_K$ is pro-$p$ and has finite index in $J$. The kernel of reduction from $\operatorname{Aut}_{\mathbb Z_\ell}(T_\ell A)$ to $\operatorname{Aut}_{\mathbb F_\ell}(T_\ell A/\ell T_\ell A)$ is pro-$\ell$. Its intersection with $P$ is trivial, since it is both pro-$p$ and pro-$\ell$. Thus $P$ injects into the finite automorphism group of $T_\ell A/\ell T_\ell A$, so $J$ is finite. The finite-inertia consequence of the Néron–Ogg–Shafarevich criterion now gives potential good reduction.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for good reduction

## Proof depends on

- [Néron model of an abelian variety](../neron-model.md), for the Néron–Ogg–Shafarevich criterion

## Sources

- J. S. Milne, *Complex Multiplication*, course notes, version 0.10 (2020), <https://www.jmilne.org/math/CourseNotes/CM.pdf>, Chapter II, §6, p. 51, Corollary 6.13 and its proof, and the finite-inertia criterion in the paragraph immediately after Theorem 6.12.
