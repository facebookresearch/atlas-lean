# The isotypic idempotent of a character

Let $G$ be a finite group, $K$ a field with a ring homomorphism $\varphi \colon K \to \mathbb{C}$, and $\chi$ the character of an
irreducible complex representation $V_\chi$ of $G$ whose values lie in $\varphi(K)$; write $\chi_K = \varphi^{-1} \circ \chi$. Then
$$e_\chi = \frac{\chi(1)}{|G|} \sum_{g \in G} \chi_K(g^{-1})\, g \in K[G]$$
is a central idempotent of $K[G]$, and for every representation $W$ of $G$ over $K$, $e_\chi$ acts on the complex base change
$\mathbb{C} \otimes_K W$ ([Base change of a representation](base-change-of-a-representation.md)) as the isotypic projection
([The isotypic projection of a complex representation](the-isotypic-projection-of-a-complex-representation.md)).

Proof. The image of $e_\chi$ in $\mathbb{C}[G]$ acts on every complex representation as the isotypic projection, in particular on the
regular representation, where it is left multiplication; so $e_\chi^2 = e_\chi$, as $K[G] \to \mathbb{C}[G]$ is injective. It is central as
$\chi$ is a class function.

## Depends on

- [Base change of a representation](base-change-of-a-representation.md)
- [The isotypic projection of a complex representation](the-isotypic-projection-of-a-complex-representation.md)

## Proof depends on

- [The isotypic projection of a complex representation](the-isotypic-projection-of-a-complex-representation.md)

## Sources

- J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42, Springer (1977), §2.6,
  Theorem 8, and §12.2 (cited, not read).
