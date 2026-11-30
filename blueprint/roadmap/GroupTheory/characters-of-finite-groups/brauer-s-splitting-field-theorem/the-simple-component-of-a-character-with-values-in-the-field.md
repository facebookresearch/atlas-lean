# The simple component of a character with values in the field

Let $G$ be a finite group, $K$ a field with a ring homomorphism $\varphi \colon K \to \mathbb{C}$, and $\chi$ the character of an
irreducible complex representation $V_\chi$ of $G$ whose values lie in $\varphi(K)$; write $\chi_K = \varphi^{-1} \circ \chi$. Let $e_\chi \in K[G]$ be its isotypic idempotent ([The isotypic idempotent of a character](the-isotypic-idempotent-of-a-character.md)).
Then the ring $e_\chi K[G]$ is simple. Consequently there is an irreducible representation $U$ of $G$ over $K$ with $e_\chi U = U$,
unique up to isomorphism, and every irreducible representation $U'$ of $G$ over $K$ is either isomorphic to $U$ or satisfies
$e_\chi U' = 0$.

Proof. A central idempotent $f$ of $K[G]$ with $f e_\chi = f$ is a central idempotent of $\mathbb{C}[G]$ below $e_\chi$, which is a primitive
central idempotent of $\mathbb{C}[G]$, so $f \in \{0, e_\chi\}$. The ring $e_\chi K[G]$ is semisimple (Maschke) with no central idempotents
other than $0$ and $1$, hence simple, and all modules over a simple artinian ring are isotypic.

## Depends on

- [The isotypic idempotent of a character](the-isotypic-idempotent-of-a-character.md)

## Proof depends on

- [The isotypic idempotent of a character](the-isotypic-idempotent-of-a-character.md)

## Sources

- I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press (1976); Dover reprint (1994), (9.21) and
  (10.1)–(10.3) (cited, not read).
