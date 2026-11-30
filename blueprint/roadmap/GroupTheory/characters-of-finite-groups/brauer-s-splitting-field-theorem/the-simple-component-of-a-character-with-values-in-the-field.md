# The simple component of a character with values in the field

Let $G$ be a finite group, $K$ a field with a ring homomorphism $\varphi \colon K \to \mathbb{C}$, and $\chi$ the character of an
irreducible complex representation $V_\chi$ of $G$ whose values lie in $\varphi(K)$; write $\chi_K = \varphi^{-1} \circ \chi$. Let $e_\chi \in K[G]$ be its isotypic idempotent ([The isotypic idempotent of a character](the-isotypic-idempotent-of-a-character.md)).
Then there is an irreducible representation $U$ of $G$ on a finite-dimensional $K$-vector space with $e_\chi U = U$, unique up to
isomorphism, and $e_\chi U' = 0$ for every irreducible representation $U'$ of $G$ over $K$ not isomorphic to $U$.

Proof. As $e_\chi \neq 0$, some irreducible summand $U$ of the regular representation $K[G]$ (Maschke) has $e_\chi U \neq 0$; since $e_\chi$ is a
central idempotent, $e_\chi U$ is a nonzero subrepresentation, so $e_\chi U = U$, and likewise $e_\chi U' \in \{0, U'\}$ for every irreducible
$U'$. If $e_\chi U' = U'$, then by [The isotypic idempotent of a character](the-isotypic-idempotent-of-a-character.md) both $\mathbb{C} \otimes_K U$
and $\mathbb{C} \otimes_K U'$ are nonzero and $\chi$-isotypic, so there is a nonzero $G$-map between them. The $G$-maps
$\mathbb{C} \otimes_K U \to \mathbb{C} \otimes_K U'$ are the base change of the $G$-maps $U \to U'$ (the invariants of $G$ on
$\operatorname{Hom}_K(U, U')$, a kernel, commute with the flat base change to $\mathbb{C}$), so there is a nonzero $G$-map $U \to U'$, an
isomorphism by Schur's lemma.

## Depends on

- [The isotypic idempotent of a character](the-isotypic-idempotent-of-a-character.md)

## Proof depends on

- [The isotypic idempotent of a character](the-isotypic-idempotent-of-a-character.md)
- [Base change of a representation](base-change-of-a-representation.md)

## Sources

- I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press (1976); Dover reprint (1994), (9.21) and
  (10.1)–(10.3) (cited, not read).
