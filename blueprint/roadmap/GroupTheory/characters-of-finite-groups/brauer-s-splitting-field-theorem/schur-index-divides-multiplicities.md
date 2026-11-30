# Schur index divides multiplicities

Let $G$ be a finite group, $K \subseteq \mathbb{C}$ a subfield, and $\chi$ an irreducible complex character of $G$. Its Schur index
$m_K(\chi)$ is the least degree $[M : K(\chi)]$ of a finite extension $M \subseteq \mathbb{C}$ of the field $K(\chi)$ generated over $K$ by
the values of $\chi$ such that $\chi$ is the character of a representation of $G$ over $M$. Then for every representation $\sigma$ of $G$ on
a finite-dimensional $K$-vector space $W$, with complex base change $\mathbb{C} \otimes_K W$
([Base change of a representation](base-change-of-a-representation.md)), $m_K(\chi)$ divides the multiplicity
$\langle \chi, \chi_{\mathbb{C} \otimes_K W} \rangle$ of $\chi$ in $\mathbb{C} \otimes_K W$.

## Depends on

- [Base change of a representation](base-change-of-a-representation.md)

## Expansion

This node is still to be broken down. A good expansion, following Isaacs, states and links:

- the $\chi$-isotypic simple component $A_\chi$ of the semisimple algebra $K[G]$ (Maschke and Wedderburn) and its unique simple
  module $U$, with $\operatorname{End}_{K[G]}(U) = D$ a division algebra whose center is $K(\chi)$;
- the dimension of a finite-dimensional central division algebra over its center is a square, $\dim_{K(\chi)} D = m^2$;
- the character of $\mathbb{C} \otimes_K U$ is $m \sum_\tau \chi^\tau$, summed over the embeddings $\tau$ of $K(\chi)$ over $K$, with
  $m = m_K(\chi)$;
- every representation of $G$ over $K$ is a direct sum of simple ones, so the multiplicity of $\chi$ in it is a multiple of $m$.

Mathlib's Wedderburn–Artin theorem and its central algebras give the first input; the square dimension and the identification
of $m$ with the Schur index are the missing inputs.

## Sources

- I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press (1976); Dover reprint (1994), (10.1) and (10.2), Chapter 10 (cited, not read).
- J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42, Springer (1977), §12.2 (cited, not read).
